import Lake

open Lake DSL

package canon where
  leanOptions := #[⟨`autoImplicit, false⟩]

-- Mathlib v4.33.1
require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "0df444a360eaa60ab8c11dca51a86af692955474"

-- One file for each result: it compares the proof with the statement and prints the axioms.
@[default_target]
lean_lib Check where
  globs := #[.submodules `Check]

-- Definitions, statements and proofs.
lean_lib Canon where
  globs := #[.submodules `Canon]
