import Canon.Other.Proofs.Lemmas.Skein.ModelReduction
import Canon.Other.Proofs.Lemmas.Skein.Reduced.Kernel
import Canon.Other.Proofs.Lemmas.Skein.StatedComponents.Algebra
import Canon.Other.Proofs.Lemmas.Skein.StatedComponents.CornerArc

/-!
# The reduced stated skein algebra of a disjoint union

A bad arc lies over one of two complementary closed and open parts of a marked surface, where it
is a bad arc again. So the reduced stated skein algebra of the surface is the tensor product of
those of the parts.

## Main results

* `Canon.Skein.ReducedStatedSkeinAlgebra.exists_tensorEquiv`.
-/

noncomputable section

open Set Function TopologicalSpace
open scoped Manifold ContDiff TensorProduct

namespace Canon.Skein

namespace ReducedStatedSkeinAlgebra

variable (S : MarkedSurface) {R : Type*} [CommRing R] (u : Rˣ)
  {W W' : Opens S.carrier} (hW : IsClosed (W : Set S.carrier)) (hW' : IsClosed (W' : Set S.carrier))

/-- The complementary parts of the punctured surface. -/
lemma isCompl_puncturedPart (hWW' : IsCompl (W : Set S.carrier) W') :
    IsCompl (S.puncturedPart W : Set S.punctured) (S.puncturedPart W') :=
  ⟨hWW'.disjoint.preimage Subtype.val, codisjoint_iff.2 (eq_univ_of_forall fun x =>
    hWW'.sup_eq_top.ge (mem_univ (x : S.carrier)))⟩

/-- A part induces a homomorphism of reduced stated skein algebras. -/
theorem exists_pushPartHom :
    ∃ f : ReducedStatedSkeinAlgebra (S.restrictClopen W hW) u →ₐ[R] ReducedStatedSkeinAlgebra S u,
      ∀ A, f (mk _ u A) = mk S u (A.pushPart hW) := by
  obtain ⟨j, hj⟩ := StatedSkeinAlgebra.exists_pushOpensHom S.puncturedOrientation u (R := R)
    (isEdgeReflecting_of_isClosed (MarkedSurface.isClosed_puncturedPart (W := W) hW))
  let g := ((quotientMap S u).comp j).comp (StatedSkeinAlgebra.mapHom
    (S.isOrientationPreserving_puncturedPartDiffeomorph W hW) u)
  have hg : ∀ A, g (StatedSkeinAlgebra.mk _ u A) = mk S u (A.pushPart hW) := fun A => by
    simp only [g, AlgHom.comp_apply, StatedSkeinAlgebra.mapHom_mk, hj]
    rfl
  obtain ⟨f, hf⟩ := exists_comp_quotientMap_eq (f := g) fun A hA => by
    rw [hg, mk_eq_zero S hA.pushPart]
  exact ⟨f, fun A => (DFunLike.congr_fun hf _).trans (hg A)⟩

/-- The reduced stated skein algebra of a disjoint union is the tensor product of those of the
parts: a tangle goes to the tensor product of the classes of its parts. -/
theorem exists_tensorEquiv (hWW' : IsCompl (W : Set S.carrier) W') :
    ∃ e : ReducedStatedSkeinAlgebra S u ≃ₐ[R]
        ReducedStatedSkeinAlgebra (S.restrictClopen W hW) u ⊗[R]
          ReducedStatedSkeinAlgebra (S.restrictClopen W' hW') u,
      (∀ (α : StatedTangle S.punctured) A B,
        IsOpensPart α (A.map (S.puncturedPartDiffeomorph W hW)) →
        IsOpensPart α (B.map (S.puncturedPartDiffeomorph W' hW')) →
          e (mk S u α) = mk _ u A ⊗ₜ mk _ u B) ∧
      ∀ A B, e.symm (mk _ u A ⊗ₜ mk _ u B) =
        mk S u ((A.pushPart hW).stack (B.pushPart hW')) := by
  set o := S.puncturedOrientation
  have hU := isCompl_puncturedPart S hWW'
  obtain ⟨e₁, he₁⟩ := StatedSkeinAlgebra.exists_tensorEquiv o u (R := R) hU
  set φ := S.puncturedPartDiffeomorph W hW
  set φ' := S.puncturedPartDiffeomorph W' hW'
  have hφ : IsOrientationPreserving (o.restrict (S.puncturedPart W))
      (S.restrictClopen W hW).puncturedOrientation φ.symm :=
    (S.isOrientationPreserving_puncturedPartDiffeomorph W hW).of_inverse φ.contMDiff
      φ.symm.contMDiff φ.apply_symm_apply
  have hφ' : IsOrientationPreserving (o.restrict (S.puncturedPart W'))
      (S.restrictClopen W' hW').puncturedOrientation φ'.symm :=
    (S.isOrientationPreserving_puncturedPartDiffeomorph W' hW').of_inverse φ'.contMDiff
      φ'.symm.contMDiff φ'.apply_symm_apply
  let ρ := (Algebra.TensorProduct.map ((quotientMap _ u).comp (StatedSkeinAlgebra.mapHom hφ u))
      ((quotientMap _ u).comp (StatedSkeinAlgebra.mapHom hφ' u))).comp e₁.toAlgHom
  have hρ : ∀ α A B, IsOpensPart α (A.map φ) → IsOpensPart α (B.map φ') →
      ρ (StatedSkeinAlgebra.mk o u α) = mk _ u A ⊗ₜ mk _ u B := fun α A B hA hB => by
    show Algebra.TensorProduct.map _ _ (e₁ _) = _
    rw [he₁ α _ _ hA hB, Algebra.TensorProduct.map_tmul, AlgHom.comp_apply, AlgHom.comp_apply,
      StatedSkeinAlgebra.mapHom_mk, StatedSkeinAlgebra.mapHom_mk]
    exact congrArg₂ (· ⊗ₜ[R] ·)
      (congrArg (mk _ u) (StatedTangle.map_symm_map φ.symm A))
      (congrArg (mk _ u) (StatedTangle.map_symm_map φ'.symm B))
  have hkill : ∀ α, IsBadArc S α → ρ (StatedSkeinAlgebra.mk o u α) = 0 := by
    rintro α ⟨⟨p, hc⟩, hn⟩
    obtain ⟨A, σ, τ, hA, hA'⟩ := exists_isMarkedPart hW α
    obtain ⟨B, σ', τ', hB, hB'⟩ := exists_isMarkedPart hW' α
    rw [hρ α A B hA' hB']
    rcases hWW'.sup_eq_top.ge (mem_univ p) with hp | hp
    · rw [mk_eq_zero _ (IsBadArc.part hA hA' hc hn hp), TensorProduct.zero_tmul]
    · rw [mk_eq_zero _ (IsBadArc.part hB hB' hc hn hp), TensorProduct.tmul_zero]
  obtain ⟨Φ, hΦ⟩ := exists_comp_quotientMap_eq hkill
  have hΦ' : ∀ α A B, IsOpensPart α (A.map φ) → IsOpensPart α (B.map φ') →
      Φ (mk S u α) = mk _ u A ⊗ₜ mk _ u B :=
    fun α A B hA hB => (DFunLike.congr_fun hΦ _).trans (hρ α A B hA hB)
  obtain ⟨i, hi⟩ := exists_pushPartHom S u (R := R) hW
  obtain ⟨i', hi'⟩ := exists_pushPartHom S u (R := R) hW'
  have hoff : ∀ {V V' : Opens S.carrier} {hV : IsClosed (V : Set S.carrier)},
      IsCompl (V : Set S.carrier) V' → ∀ (A : StatedTangle (S.restrictClopen V hV).punctured),
      ∀ z ∈ (A.pushPart hV).support, z.proj.1 ∉ S.puncturedPart V' := by
    intro V V' hV h A z hz
    rw [Tangle.support_pushOpens
        (isEdgeReflecting_of_isClosed (MarkedSurface.isClosed_puncturedPart hV))] at hz
    obtain ⟨q, -, rfl⟩ := hz
    exact h.disjoint.notMem_of_mem_left q.proj.1.2
  have hone : ∀ {V V' : Opens S.carrier} {hV : IsClosed (V : Set S.carrier)}
      {hV' : IsClosed (V' : Set S.carrier)}, IsCompl (V : Set S.carrier) V' →
      ∀ (A : StatedTangle (S.restrictClopen V hV).punctured),
      IsOpensPart (A.pushPart hV)
        ((StatedTangle.empty (S.restrictClopen V' hV').punctured).map
          (S.puncturedPartDiffeomorph V' hV')) := fun {V V' hV hV'} h A => by
    have he := isOpensPart_empty (α := A.pushPart hV) (hoff h A)
    refine ⟨Eq.trans ?_ he.1, Eq.trans ?_ he.2⟩
    · rw [(Tangle.support_eq_empty_iff _).2 ⟨rfl, rfl⟩, (Tangle.support_eq_empty_iff _).2
          ⟨rfl, rfl⟩]
    · rw [StatedTangle.statedEnds_map, StatedTangle.statedEnds_empty,
        StatedTangle.statedEnds_empty, image_empty]
  have hempty : ∀ T : MarkedSurface, mk T u (StatedTangle.empty T.punctured) = 1 := fun T => by
    rw [mk, StatedSkeinAlgebra.mk_empty, map_one]
  have hA1 : ∀ A, Φ (i (mk _ u A)) = mk _ u A ⊗ₜ 1 := fun A => by
    rw [hi, hΦ' _ A (StatedTangle.empty _) (isOpensPart_pushOpens _ _) (hone hWW' A), hempty]
  have hB1 : ∀ B, Φ (i' (mk _ u B)) = 1 ⊗ₜ mk _ u B := fun B => by
    rw [hi', hΦ' _ (StatedTangle.empty _) B (hone hWW'.symm B) (isOpensPart_pushOpens _ _), hempty]
  have hpair : ∀ α A B, IsOpensPart α (A.map φ) → IsOpensPart α (B.map φ') →
      i (mk _ u A) * i' (mk _ u B) = mk S u α := fun α A B hA hB => by
    rw [hi, hi', mk_mul_mk]
    exact congrArg (quotientMap S u) (StatedSkeinAlgebra.mk_eq_of_isIsotopic
      (StatedTangle.isIsotopic_stack_pushOpens hU hA hB))
  have hcomm : ∀ x y, Commute (i x) (i' y) := by
    intro x y
    obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective R _ x
    obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective R _ y
    refine StatedSkeinAlgebra.induction_mk (P := fun x => Commute (i (quotientMap _ u x))
      (i' (quotientMap _ u y))) x (fun A => ?_)
      (fun x z hx hz => by rw [map_add, map_add]; exact hx.add_left hz)
      fun c x hx => by rw [map_smul, map_smul]; exact hx.smul_left c
    refine StatedSkeinAlgebra.induction_mk (P := fun y => Commute (i (mk _ u A))
      (i' (quotientMap _ u y))) y (fun B => ?_)
      (fun y z hy hz => by rw [map_add, map_add]; exact hy.add_right hz)
      fun c y hy => by rw [map_smul, map_smul]; exact hy.smul_right c
    have hcomm₁ : StatedSkeinAlgebra.mk o u (A.pushPart hW) *
          StatedSkeinAlgebra.mk o u (B.pushPart hW') =
        StatedSkeinAlgebra.mk o u (B.pushPart hW') *
          StatedSkeinAlgebra.mk o u (A.pushPart hW) := e₁.injective <| by
      rw [map_mul, map_mul,
        he₁ _ _ _ (isOpensPart_pushOpens _ _) (isOpensPart_empty (hoff hWW' A)),
        he₁ _ _ _ (isOpensPart_empty (hoff hWW'.symm B)) (isOpensPart_pushOpens _ _),
        StatedSkeinAlgebra.mk_empty, StatedSkeinAlgebra.mk_empty,
        Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
      simp only [one_mul, mul_one]
    show i (mk _ u A) * i' (mk _ u B) = i' (mk _ u B) * i (mk _ u A)
    rw [hi, hi', mk, mk, ← map_mul, ← map_mul]
    exact congrArg (quotientMap S u) hcomm₁
  have hext : ∀ {T : MarkedSurface} {C : Type _} [Ring C] [Algebra R C]
      {f g : ReducedStatedSkeinAlgebra T u →ₐ[R] C},
      (∀ A, f (mk T u A) = g (mk T u A)) → f = g := fun {T C _ _ f g} h => AlgHom.ext fun x => by
    obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective R _ x
    exact DFunLike.congr_fun (StatedSkeinAlgebra.algHom_ext
      (f := f.comp (quotientMap T u)) (g := g.comp (quotientMap T u)) h) x
  have hA1' : ∀ x, Φ (i x) = x ⊗ₜ 1 := DFunLike.congr_fun
    (hext (f := Φ.comp i) (g := Algebra.TensorProduct.includeLeft) hA1)
  have hB1' : ∀ y, Φ (i' y) = 1 ⊗ₜ y := DFunLike.congr_fun
    (hext (f := Φ.comp i') (g := Algebra.TensorProduct.includeRight) hB1)
  refine ⟨AlgEquiv.ofAlgHom Φ (Algebra.TensorProduct.lift i i' hcomm) ?_ ?_, hΦ', fun A B => ?_⟩
  · refine Algebra.TensorProduct.ext (AlgHom.ext fun x => ?_) (AlgHom.ext fun y => ?_)
    · show Φ (Algebra.TensorProduct.lift i i' hcomm (x ⊗ₜ 1)) = x ⊗ₜ 1
      rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one, hA1']
    · show Φ (Algebra.TensorProduct.lift i i' hcomm (1 ⊗ₜ y)) = 1 ⊗ₜ y
      rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul, hB1']
  · refine hext fun α => ?_
    obtain ⟨A, -, -, -, hA⟩ := exists_isMarkedPart hW α
    obtain ⟨B, -, -, -, hB⟩ := exists_isMarkedPart hW' α
    show Algebra.TensorProduct.lift i i' hcomm (Φ (mk S u α)) = mk S u α
    rw [hΦ' α A B hA hB, Algebra.TensorProduct.lift_tmul, hpair α A B hA hB]
  · show Algebra.TensorProduct.lift i i' hcomm (mk _ u A ⊗ₜ mk _ u B) = _
    rw [Algebra.TensorProduct.lift_tmul, hi, hi', mk_mul_mk]

end ReducedStatedSkeinAlgebra

end Canon.Skein

end
