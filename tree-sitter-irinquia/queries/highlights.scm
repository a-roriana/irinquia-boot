; Irinquia highlighting: comments, literals, special forms and calls.

(line_comment) @comment
(block_comment) @comment

(string) @string
(character) @character
(number) @number
(boolean) @constant.builtin
(keyword) @keyword

(special_head) @keyword
(operator) @operator

(quote) @punctuation.special
(datum_comment) @comment

(list "(" @punctuation.bracket ")" @punctuation.bracket)
(bracket_list "[" @punctuation.bracket "]" @punctuation.bracket)
(special_form "(" @punctuation.bracket ")" @punctuation.bracket)

; The first element of a call is the function/macro name.
(list . (identifier) @function.call)
(special_form (special_head) @keyword)

(identifier) @variable

; Type-ish names: capitalised identifiers.
((identifier) @type
  (#match? @type "^[A-Z]"))
