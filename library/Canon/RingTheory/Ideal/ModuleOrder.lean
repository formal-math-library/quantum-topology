import Canon.RingTheory.Ideal.CoherentFitting


universe u v

namespace Module

variable (R : Type u) (M : Type v) [CommRing R] [AddCommGroup M] [Module R M]

def IsOrder (d : R) : Prop :=
  IsDomain R ∧ Module.Finite R M ∧
    IsLeast {J : Ideal R | J.IsPrincipal ∧ fittingIdeal R M ≤ J} (Ideal.span {d})

end Module
