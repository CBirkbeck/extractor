import Fixture.Basic

set_option doc.verso true

/-!
# Verso module docstrings, with $`x^2`

A summary with _emphasis_, *bold* and maths $`x^2 + 1`.

## Main definitions

* {name}`Fixture.double`: a definition of another module.
* {lean}`Fixture.triple 1` : a term.

### A subsection

Its text, with {lit}`a literal`.
-/

namespace Fixture

/-- Four times, through {name}`double`. -/
def quadruple (n : Nat) : Nat := double (double n)

theorem quadruple_zero : quadruple 0 = 0 := rfl

/-!
## Main results

* {name}`Fixture.quadruple_zero`, {name}`quadruple`: named once they are declared.
-/

end Fixture
