/* Minimal LLVM-C shim for the self-hosted compiler (`selfhost/`).
 *
 * The shim is deliberately flat: every LLVM-C handle (context, module,
 * builder, type, value, basic block, ...) crosses the boundary as an `int64_t`
 * (an opaque pointer round-tripped through `intptr_t`), and array-shaped
 * parameters (`LLVMFunctionType`'s type list, `LLVMBuildCall2`'s argument
 * list) are staged in two small scratch buffers that the caller fills with
 * `irq_llvm_sig_*` / `irq_llvm_arg_*` before making the call.
 *
 * That keeps `selfhost/codegen.irq` free of pointer arithmetic: it only ever
 * declares `extern #:abi C` functions over `Int` and `String`.
 *
 * Every entry point returns `int64_t` (0 on failure where meaningful) so the
 * Irinquia side can declare a uniform `Int` return type and stay ABI-safe.
 *
 * This is disposable bootstrap scaffolding, like the rest of `runtime/`.
 */

#include <llvm-c/Core.h>
#include <llvm-c/IRReader.h>
#include <llvm-c/Analysis.h>
#include <llvm-c/Target.h>
#include <llvm-c/TargetMachine.h>

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* ------------------------------------------------------------------------ */
/* Handle conversion                                                         */
/* ------------------------------------------------------------------------ */

static int64_t wrap_ptr(void* p) { return (int64_t)(intptr_t)p; }
static void* unwrap(int64_t h) { return (void*)(intptr_t)h; }

/* ------------------------------------------------------------------------ */
/* Scratch buffers for array parameters                                      */
/* ------------------------------------------------------------------------ */

#define IRQ_LLM_MAX 256

static LLVMTypeRef g_sig_types[IRQ_LLM_MAX];
static unsigned g_sig_len = 0;

static LLVMValueRef g_call_args[IRQ_LLM_MAX];
static unsigned g_call_len = 0;

void irq_llvm_sig_reset(void) { g_sig_len = 0; }

void irq_llvm_sig_add(int64_t ty) {
  if (g_sig_len < IRQ_LLM_MAX) g_sig_types[g_sig_len++] = (LLVMTypeRef)unwrap(ty);
}

/* `irq_llvm_sig_reset` + one `irq_llvm_sig_add` per parameter, then build the
 * function type from the staged list. */
int64_t irq_llvm_fn_type(int64_t ret, int64_t vararg) {
  LLVMTypeRef ty =
      LLVMFunctionType((LLVMTypeRef)unwrap(ret), g_sig_types, g_sig_len, (LLVMBool)vararg);
  g_sig_len = 0;
  return wrap_ptr(ty);
}

void irq_llvm_arg_reset(void) { g_call_len = 0; }

void irq_llvm_arg_add(int64_t value) {
  if (g_call_len < IRQ_LLM_MAX) g_call_args[g_call_len++] = (LLVMValueRef)unwrap(value);
}

/* ------------------------------------------------------------------------ */
/* Context / module / builder                                                */
/* ------------------------------------------------------------------------ */

int64_t irq_llvm_context(void) { return wrap_ptr(LLVMContextCreate()); }

void irq_llvm_context_free(int64_t ctx) { LLVMContextDispose((LLVMContextRef)unwrap(ctx)); }

int64_t irq_llvm_module(int64_t ctx, const char* name) {
  return wrap_ptr(LLVMModuleCreateWithNameInContext(name ? name : "selfhost",
                                                    (LLVMContextRef)unwrap(ctx)));
}

void irq_llvm_module_free(int64_t mod) { LLVMDisposeModule((LLVMModuleRef)unwrap(mod)); }

int64_t irq_llvm_builder(int64_t ctx) {
  return wrap_ptr(LLVMCreateBuilderInContext((LLVMContextRef)unwrap(ctx)));
}

void irq_llvm_builder_free(int64_t builder) { LLVMDisposeBuilder((LLVMBuilderRef)unwrap(builder)); }

/* ------------------------------------------------------------------------ */
/* Types                                                                     */
/* ------------------------------------------------------------------------ */

int64_t irq_llvm_ty_void(int64_t ctx) {
  return wrap_ptr(LLVMVoidTypeInContext((LLVMContextRef)unwrap(ctx)));
}

int64_t irq_llvm_ty_i1(int64_t ctx) {
  return wrap_ptr(LLVMInt1TypeInContext((LLVMContextRef)unwrap(ctx)));
}

int64_t irq_llvm_ty_i8(int64_t ctx) {
  return wrap_ptr(LLVMInt8TypeInContext((LLVMContextRef)unwrap(ctx)));
}

int64_t irq_llvm_ty_i64(int64_t ctx) {
  return wrap_ptr(LLVMInt64TypeInContext((LLVMContextRef)unwrap(ctx)));
}

/* An opaque pointer (`ptr` in modern LLVM). */
int64_t irq_llvm_ty_ptr(int64_t ctx) {
  return wrap_ptr(LLVMPointerType(LLVMInt8TypeInContext((LLVMContextRef)unwrap(ctx)), 0));
}

int64_t irq_llvm_ty_array(int64_t elem, int64_t count) {
  return wrap_ptr(LLVMArrayType((LLVMTypeRef)unwrap(elem), (unsigned)count));
}

/* ------------------------------------------------------------------------ */
/* Functions and basic blocks                                                */
/* ------------------------------------------------------------------------ */

int64_t irq_llvm_add_function(int64_t mod, const char* name, int64_t fnty) {
  return wrap_ptr(LLVMAddFunction((LLVMModuleRef)unwrap(mod), name, (LLVMTypeRef)unwrap(fnty)));
}

/* Returns 0 when the module has no such function. */
int64_t irq_llvm_get_function(int64_t mod, const char* name) {
  LLVMValueRef fn = LLVMGetNamedFunction((LLVMModuleRef)unwrap(mod), name);
  return fn ? wrap_ptr(fn) : 0;
}

/* The function type of a declared function (`LLVMGlobalGetValueType`), so a
   call site does not need its own copy of the signature table. */
int64_t irq_llvm_value_type(int64_t fn) {
  return wrap_ptr(LLVMGlobalGetValueType((LLVMValueRef)unwrap(fn)));
}

int64_t irq_llvm_append_block(int64_t ctx, int64_t fn, const char* name) {
  return wrap_ptr(LLVMAppendBasicBlockInContext((LLVMContextRef)unwrap(ctx),
                                                (LLVMValueRef)unwrap(fn), name));
}

void irq_llvm_position_end(int64_t builder, int64_t block) {
  LLVMPositionBuilderAtEnd((LLVMBuilderRef)unwrap(builder), (LLVMBasicBlockRef)unwrap(block));
}

/* ------------------------------------------------------------------------ */
/* Constants                                                                 */
/* ------------------------------------------------------------------------ */

int64_t irq_llvm_const_i64(int64_t ctx, int64_t value) {
  return wrap_ptr(LLVMConstInt(LLVMInt64TypeInContext((LLVMContextRef)unwrap(ctx)),
                               (unsigned long long)value, 1));
}

int64_t irq_llvm_const_i1(int64_t ctx, int64_t value) {
  return wrap_ptr(LLVMConstInt(LLVMInt1TypeInContext((LLVMContextRef)unwrap(ctx)),
                               (unsigned long long)value, 0));
}

/* A NUL-terminated global string, usable as a C `char*`. */
int64_t irq_llvm_const_string(int64_t mod, const char* text) {
  LLVMModuleRef m = (LLVMModuleRef)unwrap(mod);
  size_t len = text ? strlen(text) : 0;
  LLVMValueRef data = LLVMConstStringInContext(LLVMGetModuleContext(m), text ? text : "", len, 0);
  LLVMValueRef global = LLVMAddGlobal(m, LLVMTypeOf(data), "irq.str");
  LLVMSetInitializer(global, data);
  LLVMSetGlobalConstant(global, 1);
  LLVMSetUnnamedAddr(global, 1);
  return wrap_ptr(global);
}

/* ------------------------------------------------------------------------ */
/* Instructions                                                              */
/* ------------------------------------------------------------------------ */

int64_t irq_llvm_add(int64_t b, int64_t x, int64_t y) {
  return wrap_ptr(LLVMBuildAdd((LLVMBuilderRef)unwrap(b), (LLVMValueRef)unwrap(x),
                               (LLVMValueRef)unwrap(y), "add"));
}

int64_t irq_llvm_sub(int64_t b, int64_t x, int64_t y) {
  return wrap_ptr(LLVMBuildSub((LLVMBuilderRef)unwrap(b), (LLVMValueRef)unwrap(x),
                               (LLVMValueRef)unwrap(y), "sub"));
}

int64_t irq_llvm_mul(int64_t b, int64_t x, int64_t y) {
  return wrap_ptr(LLVMBuildMul((LLVMBuilderRef)unwrap(b), (LLVMValueRef)unwrap(x),
                               (LLVMValueRef)unwrap(y), "mul"));
}

int64_t irq_llvm_sdiv(int64_t b, int64_t x, int64_t y) {
  return wrap_ptr(LLVMBuildSDiv((LLVMBuilderRef)unwrap(b), (LLVMValueRef)unwrap(x),
                                (LLVMValueRef)unwrap(y), "div"));
}

int64_t irq_llvm_srem(int64_t b, int64_t x, int64_t y) {
  return wrap_ptr(LLVMBuildSRem((LLVMBuilderRef)unwrap(b), (LLVMValueRef)unwrap(x),
                                (LLVMValueRef)unwrap(y), "rem"));
}

int64_t irq_llvm_neg(int64_t b, int64_t x) {
  return wrap_ptr(LLVMBuildNeg((LLVMBuilderRef)unwrap(b), (LLVMValueRef)unwrap(x), "neg"));
}

int64_t irq_llvm_not(int64_t b, int64_t x) {
  return wrap_ptr(LLVMBuildNot((LLVMBuilderRef)unwrap(b), (LLVMValueRef)unwrap(x), "not"));
}

int64_t irq_llvm_and(int64_t b, int64_t x, int64_t y) {
  return wrap_ptr(LLVMBuildAnd((LLVMBuilderRef)unwrap(b), (LLVMValueRef)unwrap(x),
                               (LLVMValueRef)unwrap(y), "and"));
}

int64_t irq_llvm_or(int64_t b, int64_t x, int64_t y) {
  return wrap_ptr(LLVMBuildOr((LLVMBuilderRef)unwrap(b), (LLVMValueRef)unwrap(x),
                              (LLVMValueRef)unwrap(y), "or"));
}

/* `pred`: 0 = eq, 1 = ne, 2 = slt, 3 = sle, 4 = sgt, 5 = sge. */
int64_t irq_llvm_icmp(int64_t b, int64_t pred, int64_t x, int64_t y) {
  LLVMIntPredicate p;
  switch (pred) {
    case 0: p = LLVMIntEQ; break;
    case 1: p = LLVMIntNE; break;
    case 2: p = LLVMIntSLT; break;
    case 3: p = LLVMIntSLE; break;
    case 4: p = LLVMIntSGT; break;
    default: p = LLVMIntSGE; break;
  }
  return wrap_ptr(LLVMBuildICmp((LLVMBuilderRef)unwrap(b), p, (LLVMValueRef)unwrap(x),
                                (LLVMValueRef)unwrap(y), "cmp"));
}

int64_t irq_llvm_select(int64_t b, int64_t cond, int64_t a, int64_t c) {
  return wrap_ptr(LLVMBuildSelect((LLVMBuilderRef)unwrap(b), (LLVMValueRef)unwrap(cond),
                                  (LLVMValueRef)unwrap(a), (LLVMValueRef)unwrap(c), "sel"));
}

void irq_llvm_br(int64_t b, int64_t target) {
  LLVMBuildBr((LLVMBuilderRef)unwrap(b), (LLVMBasicBlockRef)unwrap(target));
}

void irq_llvm_cond_br(int64_t b, int64_t cond, int64_t then_bb, int64_t else_bb) {
  LLVMBuildCondBr((LLVMBuilderRef)unwrap(b), (LLVMValueRef)unwrap(cond),
                  (LLVMBasicBlockRef)unwrap(then_bb), (LLVMBasicBlockRef)unwrap(else_bb));
}

void irq_llvm_ret(int64_t b, int64_t value) {
  LLVMBuildRet((LLVMBuilderRef)unwrap(b), (LLVMValueRef)unwrap(value));
}

void irq_llvm_ret_void(int64_t b) { LLVMBuildRetVoid((LLVMBuilderRef)unwrap(b)); }

void irq_llvm_unreachable(int64_t b) { LLVMBuildUnreachable((LLVMBuilderRef)unwrap(b)); }

/* Call a function using the arguments staged with `irq_llvm_arg_*`. */
int64_t irq_llvm_call(int64_t b, int64_t fnty, int64_t fn) {
  LLVMTypeRef ft = (LLVMTypeRef)unwrap(fnty);
  const char* name =
      (LLVMGetTypeKind(LLVMGetReturnType(ft)) == LLVMVoidTypeKind) ? "" : "call";
  LLVMValueRef call =
      LLVMBuildCall2((LLVMBuilderRef)unwrap(b), ft,
                     (LLVMValueRef)unwrap(fn), g_call_args, g_call_len, name);
  g_call_len = 0;
  return wrap_ptr(call);
}

/* Mark `value` as the tail of a call: the caller's frame is dismantled and the
 * callee is entered with a jump, so unbounded self- and mutual recursion in
 * tail position runs in constant stack.
 *
 * The Irinquia side only ever hands over a value it knows is a call in tail
 * position (the value a block's `ret` returns, or the last call before a
 * `ret void`), and only from a function that owns no `_setjmp` context and no
 * continuation-context record (`selfhost/emit_llvm.irq`), so no live
 * `jmp_buf` and no frame the runtime can jump back into is destroyed by the
 * jump.  Anything else is returned untouched. */
int64_t irq_llvm_tail(int64_t value) {
  LLVMValueRef v = (LLVMValueRef)unwrap(value);
  if (v && LLVMIsAInstruction(v) && LLVMGetInstructionOpcode(v) == LLVMCall)
    LLVMSetTailCall(v, 1);
  return value;
}

int64_t irq_llvm_phi(int64_t b, int64_t ty) {
  return wrap_ptr(
      LLVMBuildPhi((LLVMBuilderRef)unwrap(b), (LLVMTypeRef)unwrap(ty), "phi"));
}

void irq_llvm_phi_add(int64_t phi, int64_t value, int64_t block) {
  LLVMValueRef incoming = (LLVMValueRef)unwrap(value);
  LLVMBasicBlockRef bb = (LLVMBasicBlockRef)unwrap(block);
  LLVMAddIncoming((LLVMValueRef)unwrap(phi), &incoming, &bb, 1);
}

/* An alloca slot in the entry block, for `set!`-style mutable locals. */
int64_t irq_llvm_alloca(int64_t b, int64_t ty) {
  return wrap_ptr(LLVMBuildAlloca((LLVMBuilderRef)unwrap(b), (LLVMTypeRef)unwrap(ty), "slot"));
}

/* The block the builder is currently positioned at: phi incoming blocks must
 * name the *end* block of each branch, not its entry. */
int64_t irq_llvm_current_block(int64_t b) {
  return wrap_ptr(LLVMGetInsertBlock((LLVMBuilderRef)unwrap(b)));
}

/* Returns 1 if the current basic block already has a terminator instruction. */
int64_t irq_llvm_has_terminator(int64_t b) {
  LLVMBasicBlockRef bb = LLVMGetInsertBlock((LLVMBuilderRef)unwrap(b));
  return (bb && LLVMGetBasicBlockTerminator(bb) != NULL) ? 1 : 0;
}

/* The `index`-th parameter of a function, used to bind `define` parameters. */
int64_t irq_llvm_get_param(int64_t fn, int64_t index) {
  return wrap_ptr(LLVMGetParam((LLVMValueRef)unwrap(fn), (unsigned)index));
}

int64_t irq_llvm_load(int64_t b, int64_t ty, int64_t ptr) {
  return wrap_ptr(LLVMBuildLoad2((LLVMBuilderRef)unwrap(b), (LLVMTypeRef)unwrap(ty),
                                 (LLVMValueRef)unwrap(ptr), "load"));
}

void irq_llvm_store(int64_t b, int64_t value, int64_t ptr) {
  LLVMBuildStore((LLVMBuilderRef)unwrap(b), (LLVMValueRef)unwrap(value),
                 (LLVMValueRef)unwrap(ptr));
}

/* ------------------------------------------------------------------------ */
/* Representation changes the flat shim keeps out of `selfhost/`             */
/* ------------------------------------------------------------------------ */

/* `int64` -> `ptr` for slot values that hold strings or handles. */
int64_t irq_llvm_ptr_to_i64(int64_t b, int64_t v, int64_t ty) {
  return wrap_ptr(LLVMBuildPtrToInt((LLVMBuilderRef)unwrap(b), (LLVMValueRef)unwrap(v),
                                    (LLVMTypeRef)unwrap(ty), "p2i"));
}

int64_t irq_llvm_i64_to_ptr(int64_t b, int64_t v, int64_t ty) {
  return wrap_ptr(LLVMBuildIntToPtr((LLVMBuilderRef)unwrap(b), (LLVMValueRef)unwrap(v),
                                    (LLVMTypeRef)unwrap(ty), "i2p"));
}

int64_t irq_llvm_zext_i1(int64_t b, int64_t v, int64_t ty) {
  return wrap_ptr(LLVMBuildZExt((LLVMBuilderRef)unwrap(b), (LLVMValueRef)unwrap(v),
                                (LLVMTypeRef)unwrap(ty), "zext"));
}

/* ------------------------------------------------------------------------ */
/* Verification, printing, object emission                                   */
/* ------------------------------------------------------------------------ */

/* Returns 1 when the module verifies, 0 otherwise (the message goes to
 * stderr), so the caller can bail out with a plain integer test. */
int64_t irq_llvm_verify(int64_t mod) {
  char* message = NULL;
  LLVMBool broken =
      LLVMVerifyModule((LLVMModuleRef)unwrap(mod), LLVMReturnStatusAction, &message);
  if (broken) {
    fprintf(stderr, "selfhost: llvm module is broken: %s\n", message ? message : "?");
    LLVMDisposeMessage(message);
    return 0;
  }
  LLVMDisposeMessage(message);
  return 1;
}

/* The returned buffer is owned by the caller and must be released with
 * `irq_llvm_free_string`. */
char* irq_llvm_print_module(int64_t mod) {
  return LLVMPrintModuleToString((LLVMModuleRef)unwrap(mod));
}

void irq_llvm_free_string(char* text) {
  if (text) LLVMDisposeMessage(text);
}

int64_t irq_llvm_emit_object(int64_t mod, const char* path) {
  LLVMInitializeNativeTarget();
  LLVMInitializeNativeAsmPrinter();
  LLVMInitializeNativeAsmParser();

  char* triple = LLVMGetDefaultTargetTriple();
  if (!triple) {
    fprintf(stderr, "selfhost: cannot determine the target triple\n");
    return 0;
  }

  LLVMTargetRef target = NULL;
  char* error = NULL;
  if (LLVMGetTargetFromTriple(triple, &target, &error)) {
    fprintf(stderr, "selfhost: no target for %s: %s\n", triple, error ? error : "?");
    LLVMDisposeMessage(error);
    free(triple);
    return 0;
  }

  LLVMTargetMachineRef machine = LLVMCreateTargetMachine(
      target, triple, "", "", LLVMCodeGenLevelDefault, LLVMRelocDefault, LLVMCodeModelDefault);
  if (!machine) {
    fprintf(stderr, "selfhost: cannot create a target machine\n");
    free(triple);
    return 0;
  }

  LLVMBool failed = LLVMTargetMachineEmitToFile(machine, (LLVMModuleRef)unwrap(mod), path,
                                                 LLVMObjectFile, &error);
  if (failed) {
    fprintf(stderr, "selfhost: cannot emit %s: %s\n", path, error ? error : "?");
    LLVMDisposeMessage(error);
  }

  LLVMDisposeTargetMachine(machine);
  free(triple);
  return failed ? 0 : 1;
}

/* ------------------------------------------------------------------------ */
/* One-shot continuations: setjmp contexts, field offsets, indirect calls    */
/* ------------------------------------------------------------------------ */

/* The `returns_twice` enum attribute kind id is not exported by the C API, so
 * the first request parses a one-line stub module and reads the id back out of
 * the parsed declaration.  Without the attribute the optimiser would be free to
 * assume `_setjmp` returns once, which is exactly what a resumed continuation
 * violates. */
static unsigned g_returns_twice_kind = 0;

static unsigned returns_twice_kind(LLVMContextRef ctx) {
  if (g_returns_twice_kind) return g_returns_twice_kind;
  const char* decl = "declare void @irq.rt() returns_twice\n";
  LLVMMemoryBufferRef buffer = NULL;
  LLVMModuleRef module = NULL;
  char* message = NULL;
  buffer = LLVMCreateMemoryBufferWithMemoryRangeCopy(decl, strlen(decl), "irq.rt");
  if (!buffer) return 0;
  if (LLVMParseIRInContext(ctx, buffer, &module, &message)) {
    if (message) LLVMDisposeMessage(message);
    return 0;
  }
  LLVMValueRef fn = LLVMGetNamedFunction(module, "irq.rt");
  unsigned count = fn ? LLVMGetAttributeCountAtIndex(fn, LLVMAttributeFunctionIndex) : 0;
  if (count > 0) {
    LLVMAttributeRef* attrs = (LLVMAttributeRef*)malloc(sizeof(LLVMAttributeRef) * count);
    LLVMGetAttributesAtIndex(fn, LLVMAttributeFunctionIndex, attrs);
    g_returns_twice_kind = LLVMGetEnumAttributeKind(attrs[0]);
    free(attrs);
  }
  LLVMDisposeModule(module);
  return g_returns_twice_kind;
}

/* `_setjmp(ctx) != 0` widened to i64: the `resumed` flag of a perform site. */
int64_t irq_llvm_setjmp(int64_t b, int64_t ctx_ptr) {
  LLVMBuilderRef builder = (LLVMBuilderRef)unwrap(b);
  LLVMValueRef ptr = (LLVMValueRef)unwrap(ctx_ptr);
  LLVMContextRef ctx = LLVMGetTypeContext(LLVMTypeOf(ptr));
  LLVMBasicBlockRef bb = LLVMGetInsertBlock(builder);
  LLVMModuleRef mod = LLVMGetGlobalParent(LLVMGetBasicBlockParent(bb));
  LLVMTypeRef i32 = LLVMInt32TypeInContext(ctx);
  LLVMTypeRef i64 = LLVMInt64TypeInContext(ctx);
  LLVMTypeRef param = LLVMPointerType(LLVMInt8TypeInContext(ctx), 0);
  LLVMTypeRef fnty = LLVMFunctionType(i32, &param, 1, 0);
  LLVMValueRef fn = LLVMGetNamedFunction(mod, "_setjmp");
  if (!fn) {
    fn = LLVMAddFunction(mod, "_setjmp", fnty);
    unsigned kind = returns_twice_kind(ctx);
    if (kind)
      LLVMAddAttributeAtIndex(fn, LLVMAttributeFunctionIndex,
                              LLVMCreateEnumAttribute(ctx, kind, 0));
  }
  LLVMValueRef call = LLVMBuildCall2(builder, fnty, fn, &ptr, 1, "irq.save");
  LLVMValueRef zero = LLVMConstInt(i32, 0, 0);
  LLVMValueRef ne = LLVMBuildICmp(builder, LLVMIntNE, call, zero, "irq.resumed");
  return wrap_ptr(LLVMBuildZExt(builder, ne, i64, "resumed"));
}

/* The `{ [30 x i64] jmp, ptr result }` continuation context: 31 slots. */
int64_t irq_llvm_ty_ctx(int64_t ctx) {
  return wrap_ptr(
      LLVMArrayType(LLVMInt64TypeInContext((LLVMContextRef)unwrap(ctx)), 31));
}

/* A byte-offset pointer: `ctx.result` is 30 i64 slots past the context start. */
int64_t irq_llvm_ptr_off(int64_t b, int64_t ptr, int64_t bytes) {
  LLVMBuilderRef builder = (LLVMBuilderRef)unwrap(b);
  LLVMValueRef base = (LLVMValueRef)unwrap(ptr);
  LLVMContextRef ctx = LLVMGetTypeContext(LLVMTypeOf(base));
  LLVMTypeRef i8 = LLVMInt8TypeInContext(ctx);
  LLVMValueRef index =
      LLVMConstInt(LLVMInt64TypeInContext(ctx), (unsigned long long)bytes, 0);
  return wrap_ptr(LLVMBuildGEP2(builder, i8, base, &index, 1, "off"));
}

/* Call `fn` through a value with the arguments staged by `irq_llvm_arg_*`.
 * The callee's function type is rebuilt from the staged arguments, so a
 * dynamically dispatched call needs no static signature table. */
int64_t irq_llvm_call_indirect(int64_t b, int64_t fn, int64_t ret_ty) {
  LLVMBuilderRef builder = (LLVMBuilderRef)unwrap(b);
  LLVMTypeRef params[IRQ_LLM_MAX];
  for (unsigned i = 0; i < g_call_len; i++) params[i] = LLVMTypeOf(g_call_args[i]);
  LLVMTypeRef fnty =
      LLVMFunctionType((LLVMTypeRef)unwrap(ret_ty), params, g_call_len, 0);
  const char* name = (LLVMGetTypeKind((LLVMTypeRef)unwrap(ret_ty)) == LLVMVoidTypeKind) ? "" : "icall";
  LLVMValueRef call = LLVMBuildCall2(builder, fnty, (LLVMValueRef)unwrap(fn), g_call_args,
                                     g_call_len, name);
  g_call_len = 0;
  return wrap_ptr(call);
}
