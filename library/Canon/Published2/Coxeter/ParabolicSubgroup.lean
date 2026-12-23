import Canon.GroupTheory.Coxeter.Parabolic

/-!
# Parabolic subgroups of a Coxeter group

The subgroups of a Coxeter group that subsets of its generators generate.
-/

namespace Published2.Coxeter

variable {S W : Type*} [Group W] {M : CoxeterMatrix S} (cs : CoxeterSystem M W)

/-- The **parabolic subgroup** `W_J` of a Coxeter system `(W, S)` for a subset `J` of `S`: the
subgroup of `W` that the elements of `J` generate.

See more: elias-williamson-soergel-calculus p.14 -/
def parabolicSubgroup (J : Set S) : Subgroup W := cs.parabolicSubgroup J

end Published2.Coxeter
