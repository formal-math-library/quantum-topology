import Canon.Other.Proofs.Lemmas.QuantumGroup.WeightRepresentationSupport
import Canon.Other.Proofs.QuantumGroup.WeightRepresentation.Braiding

/-!
# Monomials and weight projections of weight representations

The monomials in the `E i` and in the `F i` shift weights by the sums of their roots, and maps that
preserve weights commute with the projections on weight spaces.

## Main results

* `Canon.WeightRepresentation.monomialE_mem`, `monomialF_mem`
* `Canon.WeightRepresentation.map_weightProj`
-/

noncomputable section

namespace Canon.WeightRepresentation

universe u v w

variable {I : Type w} {D : CartanDatum I} {X : Type v} [AddCommGroup X] {R : RootDatum D X}
  {S : Type u} [CommRing S] {q : Sˣ} (V : WeightRepresentation R q)

lemma monomialE_cons (i : I) (a : List I) : V.monomialE (i :: a) = V.E i * V.monomialE a := rfl

lemma monomialF_cons (i : I) (a : List I) : V.monomialF (i :: a) = V.F i * V.monomialF a := rfl

lemma monomialE_append (a b : List I) : V.monomialE (a ++ b) = V.monomialE a * V.monomialE b := by
  simp [monomialE]

lemma monomialE_mem (a : List I) {μ : X} {v : V.space} (hv : v ∈ V.weightSpace μ) :
    V.monomialE a v ∈ V.weightSpace (μ + (a.map R.root).sum) := by
  induction a with
  | nil => simpa [monomialE] using hv
  | cons i a ih =>
    rw [List.map_cons, List.sum_cons, ← add_assoc, add_right_comm, monomialE_cons]
    exact V.E_mem i _ _ ih

lemma monomialF_mem (a : List I) {μ : X} {v : V.space} (hv : v ∈ V.weightSpace μ) :
    V.monomialF a v ∈ V.weightSpace (μ - (a.map R.root).sum) := by
  induction a with
  | nil => simpa [monomialF] using hv
  | cons i a ih =>
    rw [List.map_cons, List.sum_cons, sub_add_eq_sub_sub, sub_right_comm, monomialF_cons]
    exact V.F_mem i _ _ ih

/-- A map that preserves weights commutes with the projections. -/
lemma map_weightProj {V W : WeightRepresentation R q} (f : V.space →ₗ[S] W.space)
    (hf : ∀ μ, ∀ v ∈ V.weightSpace μ, f v ∈ W.weightSpace μ) (μ : X) (v : V.space) :
    f (V.weightProj μ v) = W.weightProj μ (f v) := by
  refine LinearMap.congr_fun (V.ext_weight (f := f ∘ₗ V.weightProj μ)
    (g := W.weightProj μ ∘ₗ f) fun ν z hz => ?_) v
  rcases eq_or_ne ν μ with rfl | hν
  · simp [V.weightProj_self hz, W.weightProj_self (hf ν z hz)]
  · simp [V.weightProj_ne hν hz, W.weightProj_ne hν (hf ν z hz)]

end Canon.WeightRepresentation

end
