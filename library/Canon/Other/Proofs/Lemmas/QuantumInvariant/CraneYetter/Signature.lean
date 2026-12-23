import Canon.Other.Proofs.Lemmas.Knot.Tangle.CrossingForm
import Canon.Other.Proofs.Lemmas.LinearAlgebra.SignatureReduction
import Canon.Other.Proofs.Lemmas.Manifold.Cup.FormOrder
import Canon.Other.Proofs.Manifold.Surgery.Presentation

/-!
# The form of the 4-simplices in the chain mail

For a real cochain `z` on the triangles the block of a 4-simplex `01234` carries
`(z 034 - z 134) z 123`. On cocycles this differs from `z 012 z 234` by an alternating sum of one
quadratic function over the five tetrahedra, so the signed sum over the 4-simplices is the cup
form. Adding twice a pairing of further coordinates with the coboundary of `z` does not change
the signature: the further coordinates are isotropic and their polar complement is the cocycles.

## Main results

* `Canon.OrientedCombinatorialFourManifold.sum_sign_mul_blockTerm`
* `Canon.OrientedCombinatorialFourManifold.sigPos_sub_sigNeg_eq_signature`
* `Canon.OrientedCombinatorialFourManifold.sigmaPos_sub_sigmaNeg_eq_signature`
-/

noncomputable section

open QuadraticMap

namespace Canon

namespace OrientedCombinatorialFourManifold

universe u

variable {V : Type u} [DecidableEq V] [Fintype V] (M : OrientedCombinatorialFourManifold V)

/-- The product of cochain values read from the two crossings of the block of a 4-simplex. -/
def blockTerm (ξ : M.Simplex 4) (z : M.Simplex 2 → ℝ) : ℝ :=
  (z (ξ.triangle 0 3 4 (by decide)) - z (ξ.triangle 1 3 4 (by decide))) *
    z (ξ.triangle 1 2 3 (by decide))

/-- The coboundary of a cochain on triangles at a tetrahedron, term by term. -/
theorem simplicialCoboundary_two_apply (z : M.Simplex 2 → ℝ) (τ : M.Simplex 3) :
    M.simplicialCoboundary ℝ 2 z τ =
      z (τ.triangle 1 2 3 (by decide)) - z (τ.triangle 0 2 3 (by decide)) +
        z (τ.triangle 0 1 3 (by decide)) - z (τ.triangle 0 1 2 (by decide)) := by
  have e : τ.face 0 = τ.triangle 1 2 3 (by decide) ∧ τ.face 1 = τ.triangle 0 2 3 (by decide) ∧
      τ.face 2 = τ.triangle 0 1 3 (by decide) ∧ τ.face 3 = τ.triangle 0 1 2 (by decide) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> exact Subtype.ext (funext fun x => by fin_cases x <;> rfl)
  show (∑ i : Fin 4, (-1 : ℝ) ^ (i : ℕ) * z (τ.face i)) = _
  obtain ⟨e₀, e₁, e₂, e₃⟩ := e
  simp only [Fin.sum_univ_four, e₀, e₁, e₂, e₃]
  norm_num
  ring

private theorem succAbove_eq : ∀ (i : Fin 5) (a : Fin 4), i.succAbove a =
    ![![1, 2, 3, 4], ![0, 2, 3, 4], ![0, 1, 3, 4], ![0, 1, 2, 4], ![0, 1, 2, 3]] i a := by
  decide

/-- A cocycle on the triangles of a 4-simplex is determined by its values at those with the first
vertex. -/
theorem cocycle_four_simplex {z : M.Simplex 2 → ℝ} (hz : M.simplicialCoboundary ℝ 2 z = 0)
    (ξ : M.Simplex 4) :
    z (ξ.triangle 2 3 4 (by decide)) = z (ξ.triangle 0 3 4 (by decide)) -
        z (ξ.triangle 0 2 4 (by decide)) + z (ξ.triangle 0 2 3 (by decide)) ∧
      z (ξ.triangle 1 3 4 (by decide)) = z (ξ.triangle 0 3 4 (by decide)) -
        z (ξ.triangle 0 1 4 (by decide)) + z (ξ.triangle 0 1 3 (by decide)) ∧
      z (ξ.triangle 1 2 4 (by decide)) = z (ξ.triangle 0 2 4 (by decide)) -
        z (ξ.triangle 0 1 4 (by decide)) + z (ξ.triangle 0 1 2 (by decide)) ∧
      z (ξ.triangle 1 2 3 (by decide)) = z (ξ.triangle 0 2 3 (by decide)) -
        z (ξ.triangle 0 1 3 (by decide)) + z (ξ.triangle 0 1 2 (by decide)) := by
  have h : ∀ i : Fin 5,
      z ((ξ.face i).triangle 1 2 3 (by decide)) - z ((ξ.face i).triangle 0 2 3 (by decide)) +
        z ((ξ.face i).triangle 0 1 3 (by decide)) - z ((ξ.face i).triangle 0 1 2 (by decide)) = 0 :=
    fun i => (M.simplicialCoboundary_two_apply z (ξ.face i)).symm.trans (congrFun hz _)
  simp only [OrderedSimplicialComplex.Simplex.triangle_face] at h
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  simp only [succAbove_eq, Matrix.cons_val] at h1 h2 h3 h4
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- On cocycles the cup product on a 4-simplex differs from its block term by the coboundary of
one quadratic function on the tetrahedra. -/
theorem cup_sub_blockTerm {z : M.Simplex 2 → ℝ} (hz : M.simplicialCoboundary ℝ 2 z = 0)
    (ξ : M.Simplex 4) :
    z (ξ.triangle 0 1 2 (by decide)) * z (ξ.triangle 2 3 4 (by decide)) - M.blockTerm ξ z =
      M.simplicialCoboundary ℝ 3 (fun τ =>
        z (τ.triangle 1 2 3 (by decide)) * (z (τ.triangle 0 2 3 (by decide)) +
          z (τ.triangle 0 1 2 (by decide)) - z (τ.triangle 1 2 3 (by decide)))) ξ := by
  have hd : ∀ w : M.Simplex 3 → ℝ, M.simplicialCoboundary ℝ 3 w ξ =
      w (ξ.face 0) - w (ξ.face 1) + w (ξ.face 2) - w (ξ.face 3) + w (ξ.face 4) := fun w => by
    show (∑ i : Fin 5, (-1 : ℝ) ^ (i : ℕ) * w (ξ.face i)) = _
    rw [Fin.sum_univ_five]
    norm_num
    ring
  simp only [hd, OrderedSimplicialComplex.Simplex.triangle_face, succAbove_eq,
    Matrix.cons_val, blockTerm]
  obtain ⟨e234, e134, e124, e123⟩ := M.cocycle_four_simplex hz ξ
  rw [e234, e134, e124, e123]
  norm_num
  ring

/-- On cocycles the signed block terms add up to the cup form. -/
theorem sum_sign_mul_blockTerm {z : M.Simplex 2 → ℝ} (hz : M.simplicialCoboundary ℝ 2 z = 0) :
    ∑ ξ, ((M.sign ξ : ℤ) : ℝ) * M.blockTerm ξ z = M.cupPairing M.sign z z := by
  refine (sub_eq_zero.1 ?_).symm
  show (∑ ξ, _) - _ = _
  rw [← Finset.sum_sub_distrib]
  simp only [← mul_sub, M.cup_sub_blockTerm hz]
  exact M.sum_sign_mul_coboundary _

/-- **Signature of a chain-mail form.** If a form on coordinates `u` of the triangles and `v` of
the tetrahedra is a function `A` of `u` plus twice the pairing of `v` with the coboundary of `u`,
and on cocycles `A` is the signed sum of the block terms, its signature is that of the
manifold. -/
theorem sigPos_sub_sigNeg_eq_signature {X : Type*} [AddCommGroup X] [Module ℝ X]
    [FiniteDimensional ℝ X] (Q : QuadraticForm ℝ X) (u : X →ₗ[ℝ] (M.Simplex 2 → ℝ))
    (v : X →ₗ[ℝ] (M.Simplex 3 → ℝ)) (huv : Function.Surjective (u.prod v))
    (A : (M.Simplex 2 → ℝ) → ℝ)
    (hQ : ∀ x, Q x = A (u x) + 2 * ∑ τ, v x τ * M.simplicialCoboundary ℝ 2 (u x) τ)
    (hA : ∀ z, M.simplicialCoboundary ℝ 2 z = 0 →
      A z = ∑ ξ, ((M.sign ξ : ℤ) : ℝ) * M.blockTerm ξ z) :
    (sigPos Q : ℤ) - sigNeg Q = M.signature := by
  classical
  have hu : Function.Surjective u := fun z => (huv (z, 0)).imp fun x hx => congrArg Prod.fst hx
  have hA0 : A 0 = 0 := by simpa [blockTerm] using hA 0 (map_zero _)
  have hI : ∀ x ∈ LinearMap.ker u, Q x = 0 := fun x hx => by
    rw [hQ, LinearMap.mem_ker.1 hx]; simp [hA0]
  let S : Submodule ℝ X := LinearMap.ker ((M.simplicialCoboundary ℝ 2).comp u)
  have hS : ∀ x, x ∈ S ↔ ∀ y ∈ LinearMap.ker u, QuadraticMap.polar Q x y = 0 := by
    have hp : ∀ x, ∀ y ∈ LinearMap.ker u, QuadraticMap.polar Q x y =
        2 * ∑ τ, v y τ * M.simplicialCoboundary ℝ 2 (u x) τ := fun x y hy => by
      rw [QuadraticMap.polar, hI y hy, hQ, hQ, map_add u, LinearMap.mem_ker.1 hy, add_zero,
        map_add v]
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      ring
    intro x
    refine ⟨fun hx y hy => ?_, fun hx => funext fun τ => ?_⟩
    · rw [hp x y hy, show M.simplicialCoboundary ℝ 2 (u x) = 0 from hx]; simp
    · obtain ⟨y, hy⟩ := huv (0, Pi.single τ 1)
      have h := hx y (congrArg Prod.fst hy)
      rw [hp x y (congrArg Prod.fst hy), show v y = Pi.single τ 1 from congrArg Prod.snd hy] at h
      simpa [Pi.single_apply] using h
  let f : S →ₗ[ℝ] LinearMap.ker (M.simplicialCoboundary ℝ 2) :=
    (u.comp S.subtype).codRestrict _ fun x => x.2
  have hf : Function.Surjective f := fun z => by
    obtain ⟨x, hx⟩ := hu z.1
    exact ⟨⟨x, show M.simplicialCoboundary ℝ 2 (u x) = 0 from hx.symm ▸ z.2⟩, Subtype.ext hx⟩
  have hres : Q.restrict S = (M.cupForm M.sign).comp f := by
    ext ⟨x, hx⟩
    have hx' : M.simplicialCoboundary ℝ 2 (u x) = 0 := hx
    show Q x = M.cupPairing M.sign (u x) (u x)
    rw [hQ, hA _ hx', M.sum_sign_mul_blockTerm hx', hx']
    simp
  rw [← QuadraticForm.sigPos_sub_sigNeg_restrict Q _ S hI hS, hres,
    QuadraticForm.sigPos_comp_of_surjective _ f hf, QuadraticForm.sigNeg_comp_of_surjective _ f hf]
  rfl

/-- A framed link drawn by a word whose form is a function of the coordinates of the triangles,
the signed block terms on cocycles, less twice the coordinates of the meridians times the
coboundary, has the signature of the manifold. -/
theorem sigmaPos_sub_sigmaNeg_eq_signature {m : ℕ}
    {d : SlicedTangle (Fin m) (SlicedTangle.NoCoupon (Fin m)) [] []} (h : d.IsComponentLabelled)
    {L : SpatialFramedLink} (hL : d.linkDiagram.RepresentsFramed L)
    {ec : M.Simplex 2 → Fin m} {dc : M.Simplex 3 → Fin m}
    (hinj : Function.Injective (Sum.elim ec dc)) (A : (M.Simplex 2 → ℝ) → ℝ)
    (hform : ∀ x : Fin m → ℝ, SlicedTangle.wordForm x d.slices =
      A (x ∘ ec) - 2 * ∑ τ, x (dc τ) * M.simplicialCoboundary ℝ 2 (x ∘ ec) τ)
    (hA : ∀ z, M.simplicialCoboundary ℝ 2 z = 0 →
      A z = ∑ ξ, ((M.sign ξ : ℤ) : ℝ) * M.blockTerm ξ z) :
    (L.sigmaPos : ℤ) - L.sigmaNeg = M.signature := by
  obtain ⟨Q, hQ⟩ := SlicedTangle.exists_quadraticForm_wordForm d.slices
  obtain ⟨hp, hn⟩ := h.sigma_eq hL Q hQ
  rw [hp, hn]
  refine M.sigPos_sub_sigNeg_eq_signature Q (LinearMap.funLeft ℝ ℝ ec) (-LinearMap.funLeft ℝ ℝ dc)
    (fun zw => ⟨Function.extend (Sum.elim ec dc) (Sum.elim zw.1 (-zw.2)) 0, ?_⟩) A
    (fun x => by simp [hQ, hform, sub_eq_add_neg, LinearMap.funLeft]) hA
  refine Prod.ext (funext fun s => hinj.extend_apply _ _ (Sum.inl s)) (funext fun τ => ?_)
  show -Function.extend (Sum.elim ec dc) _ 0 (Sum.elim ec dc (Sum.inr τ)) = _
  rw [hinj.extend_apply]
  simp

end OrientedCombinatorialFourManifold

end Canon
