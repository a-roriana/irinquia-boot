-- All math in lang.org is written in Typst syntax, because the target writer
-- is Typst.  Pandoc's org reader parses $...$ as TeX math and would mangle it,
-- so this filter bypasses texmath and emits the source verbatim.
function Math(el)
  if el.mathtype == "InlineMath" then
    return pandoc.RawInline("typst", "$" .. el.text .. "$")
  end
  return pandoc.RawBlock("typst", "$ " .. el.text .. " $")
end
