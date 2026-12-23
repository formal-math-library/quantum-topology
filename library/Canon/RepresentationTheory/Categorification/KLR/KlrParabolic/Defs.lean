import Canon.RepresentationTheory.Categorification.KLR.ParabolicInclusion.Juxtapose


noncomputable section

open QuiverHecke TensorProduct

namespace SimpleGraph

section SumHom

variable {k : Type*} [CommRing k] {A B T : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]

def sumHom (F : T → A →ₐ[k] B) (S : Finset T) (e : A) : A →ₗ[k] B :=
  ∑ t ∈ S, (F t).toLinearMap ∘ₗ LinearMap.mulRight k e

theorem sumHom_apply (F : T → A →ₐ[k] B) (S : Finset T) (e x : A) :
    sumHom F S e x = ∑ t ∈ S, F t (x * e) := by
  rw [sumHom, LinearMap.sum_apply]
  rfl

end SumHom

variable {I : Type*} {G : SimpleGraph I} {k : Type*} [CommRing k] {ν ν' μ : I →₀ ℕ}

theorem degree_add_eq (h : ν + ν' = μ) : ν.degree + ν'.degree = μ.degree := by
  rw [← h, map_add]

end SimpleGraph
