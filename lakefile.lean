import Lake
open Lake DSL

package «Teorema1181No2MulNsq73» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

@[default_target]
lean_lib «Teorema1181No2MulNsq73» where
  roots := #[`Teorema1181No2MulNsq73, `Teorema1181No2MulNsq73Verificado]
