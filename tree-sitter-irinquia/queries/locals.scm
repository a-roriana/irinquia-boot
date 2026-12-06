; Minimal locals/bracket queries: lists and brackets are scopes, and a
; special form's first identifier is a local definition.

[
  (list)
  (bracket_list)
  (special_form)
] @local.scope

(special_form
  (special_head)
  . (identifier) @local.definition)

(identifier) @local.reference
