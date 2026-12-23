/-
Holonomies on the paths of a space with values in PSL(2, ℂ).
-/
import Canon.Lemmas.SpineCalculus.MoveVec
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Homotopy.Product

/-!
# Path holonomies

A path holonomy is a homotopy invariant function on the paths of a space with values in
`PSL(2, ℂ)` that multiplies along concatenations.  It is in the class of a representation of the
fundamental group when it reads it, up to conjugation and inversion, on the loops at the base
point; it does not refer to a triangulation.  With a vector at each point it gives each path a
squared bracket, which changes with the gauge and with deformations of the space through the
vectors alone.

## Main definitions and results

* `SpineCalculus.PathHolonomy`: the holonomies.
* `SpineCalculus.PathHolonomy.InClass`: the class of a representation.
* `SpineCalculus.PathHolonomy.exists_gauge`, `exists_gauge_of_trivial`: two holonomies of one class
  differ by a gauge, so one of the trivial class is a coboundary.
* `SpineCalculus.PathHolonomy.bracket`: the squared bracket of a path.
* `SpineCalculus.PathHolonomy.bracket_deformation`: brackets after a deformation.
-/

noncomputable section

open QuantumHyperbolic
open scoped unitInterval

namespace SpineCalculus

/-- A homotopy invariant function on paths with values in `PSL(2, ℂ)`, multiplicative along
concatenations. -/
structure PathHolonomy (M : Type*) [TopologicalSpace M] where
  /-- The value on a path. -/
  toFun : ∀ {x y : M}, Path x y → PSL2
  /-- Homotopic paths have the same value. -/
  homotopic : ∀ {x y : M} {γ γ' : Path x y}, γ.Homotopic γ' → toFun γ = toFun γ'
  /-- The values multiply along a concatenation. -/
  trans : ∀ {x y z : M} (γ : Path x y) (γ' : Path y z), toFun (γ.trans γ') = toFun γ * toFun γ'

/-- The squared determinant of a vector with one moved by a conjugated element. -/
theorem sq_det2_moveVec_conj (a g b : PSL2) (v q : Fin 2 → ℂ) :
    det2 v (moveVec (a⁻¹ * g * b) q) ^ 2 =
      det2 (moveVec a v) (moveVec g (moveVec b q)) ^ 2 := by
  rw [sq_det2_moveVec_mul (a⁻¹ * g) b, sq_det2_moveVec_mul a⁻¹ g, sq_det2_moveVec_inv, det2_comm,
    neg_sq]

namespace PathHolonomy

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] (P : PathHolonomy M)
  {x y z : M}

/-- Paths with the same points have the same value, whatever the names of their ends. -/
theorem apply_congr {x' y' : M} (γ : Path x y) (γ' : Path x' y') (h : ∀ t, γ t = γ' t) :
    P.toFun γ = P.toFun γ' := by
  obtain rfl : x = x' := by rw [← γ.source, ← γ'.source, h]
  obtain rfl : y = y' := by rw [← γ.target, ← γ'.target, h]
  rw [Path.ext (funext h)]

/-- The constant path has the value one. -/
theorem apply_refl (x : M) : P.toFun (Path.refl x) = 1 := by
  have h := P.trans (Path.refl x) (Path.refl x)
  rwa [Path.refl_trans_refl, left_eq_mul] at h

/-- The reversed path has the inverse value. -/
theorem apply_symm (γ : Path x y) : P.toFun γ.symm = (P.toFun γ)⁻¹ := by
  have h := P.homotopic (γ := Path.refl x) (γ' := γ.trans γ.symm)
    ⟨Path.Homotopy.reflTransSymm γ⟩
  rw [P.trans, P.apply_refl] at h
  exact eq_inv_of_mul_eq_one_right h.symm

/-- The holonomy pulled back along a continuous map. -/
def comap (f : C(M', M)) : PathHolonomy M' where
  toFun γ := P.toFun (γ.map f.continuous)
  homotopic h := P.homotopic (h.map f)
  trans γ γ' := by rw [Path.map_trans, P.trans]

section Class

variable {x₀ : M} (ρ : FundamentalGroup M x₀ →* PSL2)

/-- The holonomy reads `ρ` on the loops at the base point, up to conjugation and inversion. -/
def InClass : Prop :=
  ∃ g : PSL2, ∀ ℓ : Path x₀ x₀,
    P.toFun ℓ = g * (ρ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ)))⁻¹ * g⁻¹

variable {P ρ}

/-- Two holonomies in the class of one representation differ by a gauge. -/
theorem exists_gauge [PathConnectedSpace M] {P' : PathHolonomy M} (h : P.InClass ρ)
    (h' : P'.InClass ρ) :
    ∃ c : M → PSL2, ∀ {x y : M} (γ : Path x y), P'.toFun γ = (c x)⁻¹ * P.toFun γ * c y := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨g', hg'⟩ := h'
  let p : ∀ x, Path x₀ x := fun x => PathConnectedSpace.somePath x₀ x
  refine ⟨fun x => (P.toFun (p x))⁻¹ * (g * g'⁻¹) * P'.toFun (p x), fun {x y} γ => ?_⟩
  have e : ∀ Q : PathHolonomy M, Q.toFun ((p x).trans (γ.trans (p y).symm)) =
      Q.toFun (p x) * (Q.toFun γ * (Q.toFun (p y))⁻¹) := fun Q => by
    rw [Q.trans, Q.trans, Q.apply_symm]
  have h1 := hg' ((p x).trans (γ.trans (p y).symm))
  have h2 := hg ((p x).trans (γ.trans (p y).symm))
  rw [e] at h1 h2
  have h3 : P'.toFun (p x) * (P'.toFun γ * (P'.toFun (p y))⁻¹) =
      g' * g⁻¹ * (P.toFun (p x) * (P.toFun γ * (P.toFun (p y))⁻¹)) * (g * g'⁻¹) := by
    rw [h1, h2]
    group
  calc P'.toFun γ
      = (P'.toFun (p x))⁻¹ * (P'.toFun (p x) * (P'.toFun γ * (P'.toFun (p y))⁻¹)) *
          P'.toFun (p y) := by group
    _ = _ := by rw [h3]; group

/-- A holonomy in the class of the trivial character is a coboundary. -/
theorem exists_gauge_of_trivial [PathConnectedSpace M] (h : P.InClass ρ) (hρ : ∀ a, ρ a = 1) :
    ∃ c : M → PSL2, ∀ {x y : M} (γ : Path x y), P.toFun γ = (c x)⁻¹ * c y := by
  obtain ⟨c, hc⟩ := exists_gauge (P := ⟨fun _ => 1, fun _ => rfl, fun _ _ => (one_mul 1).symm⟩)
    (ρ := ρ) ⟨1, fun ℓ => by simp [hρ]⟩ h
  exact ⟨c, fun {x y} γ => by rw [hc γ, mul_one]⟩

end Class

/-- The squared bracket of a path: the squared determinant of the vector at its start and the one
at its end carried along it. -/
def bracket (u : M → Fin 2 → ℂ) (γ : Path x y) : ℂ :=
  det2 (u x) (moveVec (P.toFun γ) (u y)) ^ 2

/-- Paths with the same points have the same bracket. -/
theorem bracket_congr (u : M → Fin 2 → ℂ) {x' y' : M} (γ : Path x y) (γ' : Path x' y')
    (h : ∀ t, γ t = γ' t) : P.bracket u γ = P.bracket u γ' := by
  obtain rfl : x = x' := by rw [← γ.source, ← γ'.source, h]
  obtain rfl : y = y' := by rw [← γ.target, ← γ'.target, h]
  rw [Path.ext (funext h)]

/-- A gauge changes the brackets through the vectors alone. -/
theorem bracket_gauge {P' : PathHolonomy M} (c : M → PSL2)
    (hc : ∀ {x y : M} (γ : Path x y), P'.toFun γ = (c x)⁻¹ * P.toFun γ * c y)
    (u : M → Fin 2 → ℂ) (γ : Path x y) :
    P'.bracket u γ = P.bracket (fun x => moveVec (c x) (u x)) γ := by
  unfold bracket
  rw [hc, sq_det2_moveVec_conj]

/-- The value of the holonomy on the track of a point under a deformation. -/
def track (F : C(I × M, M)) (x : M) : PSL2 :=
  P.toFun (((⟨⟨id, continuous_id⟩, rfl, rfl⟩ : Path (0 : I) 1).prod (Path.refl x)).map F.continuous)

/-- A deformation from the identity conjugates the values by those on the tracks. -/
theorem apply_deformation (F : C(I × M, M)) (hF : ∀ x, F (0, x) = x) {x y x' y' : M}
    (γ : Path x y) (γ' : Path x' y') (h : ∀ s, γ' s = F (1, γ s)) :
    P.toFun γ' = (P.track F x)⁻¹ * P.toFun γ * P.track F y := by
  let w : Path (0 : I) 1 := ⟨⟨id, continuous_id⟩, rfl, rfl⟩
  have hsq : ((w.prod (Path.refl x)).trans ((Path.refl (1 : I)).prod γ)).Homotopic
      (((Path.refl (0 : I)).prod γ).trans (w.prod (Path.refl y))) := by
    rw [Path.trans_prod_eq_prod_trans, Path.trans_prod_eq_prod_trans]
    refine ⟨Path.Homotopic.prodHomotopy ?_ ?_⟩
    · exact (Path.Homotopy.transRefl _).trans (Path.Homotopy.reflTrans _).symm
    · exact (Path.Homotopy.reflTrans _).trans (Path.Homotopy.transRefl _).symm
  have hmap := P.homotopic (hsq.map F)
  simp only [Path.map_trans, P.trans] at hmap
  rw [P.apply_congr γ' (((Path.refl (1 : I)).prod γ).map F.continuous) h,
    P.apply_congr γ (((Path.refl (0 : I)).prod γ).map F.continuous) fun s => (hF (γ s)).symm,
    mul_assoc, eq_inv_mul_iff_mul_eq]
  exact hmap

/-- After a deformation from the identity the brackets are those of the vectors at the images,
carried back along the tracks. -/
theorem bracket_deformation (F : C(I × M, M)) (hF : ∀ x, F (0, x) = x) (u : M → Fin 2 → ℂ)
    {x' y' : M} (γ : Path x y) (γ' : Path x' y') (h : ∀ s, γ' s = F (1, γ s)) :
    P.bracket (fun x => moveVec (P.track F x) (u (F (1, x)))) γ = P.bracket u γ' := by
  have hx : x' = F (1, x) := by rw [← γ'.source, h, γ.source]
  have hy : y' = F (1, y) := by rw [← γ'.target, h, γ.target]
  unfold bracket
  rw [P.apply_deformation F hF γ γ' h, sq_det2_moveVec_conj, hx, hy]

end PathHolonomy

end SpineCalculus

end
