import Canon.RingTheory.NilHecke.Idempotent


noncomputable section

open Equiv

namespace NilHeckeAlgebra

variable (R : Type*) [CommSemiring R] {n : ℕ}

def partialOfPerm (w : Perm (Fin (n + 1))) : NilHeckeAlgebra R n :=
  ((Perm.reducedWord n w).map (u R)).prod

end NilHeckeAlgebra
