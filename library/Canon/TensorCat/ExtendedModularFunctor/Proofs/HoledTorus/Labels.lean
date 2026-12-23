/-
The labels of the two seams of a surface in a modular functor.
-/
import Canon.Lemmas.Semisimple.Fusion
import Canon.Lemmas.TensorCat.TwistScalar
import Canon.TensorCat.ExtendedModularFunctor.Proofs.HoledTorus.Projective
import Canon.TensorCat.ExtendedModularFunctor.Proofs.HoledTorus.TwoSeams
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Labels.Glue

/-!
# The labels of two seams

Let a surface be glued from two spheres with three holes along two seams. A modular functor
decomposes its space by the labels `i` and `j` of the two seams, into the tensor products of the
spaces `Hom(𝟙, i ⊗ V ⊗ jᘁ)` and `Hom(𝟙, j ⊗ W ⊗ iᘁ)` for the labels `V` and `W` of the holes. So a
homeomorphism which carries the first seam to the second one and acts by a scalar forces `V` to be
the unit.

## Main results

* `StatementNotions.HoledTorus.nonempty_component_equiv`: the components.
* `StatementNotions.HoledTorus.component_comm`: they do not depend on the order of the seams.
* `StatementNotions.HoledTorus.nonempty_iso_unit`: the label of the hole.
-/

open CategoryTheory MonoidalCategory TensorCat
open BordismB BordismB.ParametrizedSurface BordismPresentation.ModularFunctor.Labels
open scoped TensorProduct DirectSum

universe v u

noncomputable section

namespace StatementNotions.HoledTorus

variable {C : Type u} [Category.{v} C] {T : ParametrizedSurface} (X : TwoSeams T)

/-- The labels of the two spheres do not depend on the order in which the seams are cut. -/
theorem labels_comm (A A' B B' : C) (l : T.index → C) :
    X.closeSecond.labels B B' (X.glueFirst.labels A A' l) =
      X.closeFirst.labels A A' (X.glueSecond.labels B B' l) := by
  funext c
  rcases keep_cases X.closeSecond c with ⟨d, rfl⟩ | rfl | rfl
  · rcases keep_cases X.glueFirst d with ⟨k, rfl⟩ | rfl | rfl
    · rw [labels_keep, labels_keep, X.keep_keep, labels_keep, labels_keep]
    · rw [labels_keep, labels_fst, X.keep_leftStart, labels_fst]
    · rw [labels_keep, labels_snd, X.keep_rightEnd, labels_snd]
  · rw [labels_fst, ← X.keep_rightStart, labels_keep, labels_fst]
  · rw [labels_snd, ← X.keep_leftEnd, labels_keep, labels_snd]

variable [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {hθ : IsRibbon θ}
  {hC : IsSemisimple C ∧ Finite (SimpleClass C)} (τ : ExtendedModularFunctor C θ hθ hC)
  {l : T.index → C}

/-- The component of a vector at the labels `i` and `j` of the first and the second seam. -/
def component (x : (τ.space T).obj l) (i j : SimpleClass C) : (τ.space X.both).obj
    (X.closeSecond.labels j.out (j.out)ᘁ (X.glueFirst.labels i.out (i.out)ᘁ l)) :=
  τ.glueIso X.closeSecond _ (τ.glueIso X.glueFirst l x i) j

/-- Vectors with the same components are equal. -/
theorem ext_component {x y : (τ.space T).obj l}
    (h : ∀ i j, component X τ x i j = component X τ y i j) : x = y :=
  (τ.glueIso X.glueFirst l).injective (DFinsupp.ext fun i =>
    (τ.glueIso X.closeSecond _).injective (DFinsupp.ext (h i)))

/-- The seams may be cut in the other order. -/
theorem component_comm (x : (τ.space T).obj l) (i j : SimpleClass C) :
    (τ.space X.both).map (eqToHom (labels_comm X i.out (i.out)ᘁ j.out (j.out)ᘁ l))
      (component X τ x i j) = τ.glueIso X.closeFirst _ (τ.glueIso X.glueSecond l x j) i :=
  τ.glueIso_comm X.closeSecond X.glueFirst X.closeFirst X.glueSecond X.keep_leftStart
    X.keep_rightEnd X.keep_rightStart X.keep_leftEnd X.keep_keep X.toFun_toFun l j i _ x

/-- **The components**: the two spheres give spaces of morphisms. -/
theorem nonempty_component_equiv (l : T.index → C) (i j : SimpleClass C) :
    Nonempty ((τ.space X.both).obj
        (X.closeSecond.labels j.out (j.out)ᘁ (X.glueFirst.labels i.out (i.out)ᘁ l)) ≃ₗ[ℂ]
      (𝟙_ C ⟶ tensorWord [i.out, l X.leftHole, (j.out)ᘁ]) ⊗[ℂ]
        (𝟙_ C ⟶ tensorWord [j.out, l X.rightHole, (i.out)ᘁ])) := by
  set m := X.closeSecond.labels j.out (j.out)ᘁ (X.glueFirst.labels i.out (i.out)ᘁ l) with hm
  let a : X.left.index → C := fun k => m (X.union.indexEquiv.symm (.inl k))
  let b : X.right.index → C := fun k => m (X.union.indexEquiv.symm (.inr k))
  have e : m = X.union.labels a b := funext fun k => by
    obtain ⟨k, rfl⟩ := X.union.indexEquiv.symm.surjective k
    rcases k with k | k <;> simp [Union.labels, a, b]
  have ha : (List.ofFn fun k => a (X.leftStandard.order k)) =
      [i.out, l X.leftHole, (j.out)ᘁ] := by
    have h0 : a (X.leftStandard.order 0) = i.out := by
      simp only [a, hm]
      rw [← X.keep_leftStart, labels_keep, labels_fst]
    have h1 : a (X.leftStandard.order 1) = l X.leftHole := by
      simp only [a, hm]
      rw [← X.keep_leftHole, labels_keep, labels_keep]
    have h2 : a (X.leftStandard.order 2) = (j.out)ᘁ := labels_snd ..
    simp [List.ofFn_succ, h0, h1, h2]
  have hb : (List.ofFn fun k => b (X.rightStandard.order k)) =
      [j.out, l X.rightHole, (i.out)ᘁ] := by
    have h0 : b (X.rightStandard.order 0) = j.out := labels_fst ..
    have h1 : b (X.rightStandard.order 1) = l X.rightHole := by
      simp only [b, hm]
      rw [← X.keep_rightHole, labels_keep, labels_keep]
    have h2 : b (X.rightStandard.order 2) = (i.out)ᘁ := by
      simp only [b, hm]
      rw [← X.keep_rightEnd, labels_keep, labels_snd]
    simp [List.ofFn_succ, h0, h1, h2]
  rw [← ha, ← hb]
  exact ⟨(FGModuleCat.isoToLinearEquiv ((τ.space X.both).mapIso (eqToIso e))).trans
    ((τ.unionIso X.union a b).trans (TensorProduct.congr (τ.sphereIso X.leftStandard a)
      (τ.sphereIso X.rightStandard b)))⟩

section Unit

variable [IsFusion ℂ C]

omit [BraidedCategory C] in
/-- There are morphisms from the unit at the labels `𝟙` and `k` of the seams, when the holes have
the labels `k` and `kᘁ`. -/
theorem nontrivial_hom_unit (k : C) [Simple k] :
    Nontrivial (𝟙_ C ⟶ tensorWord
      [(SimpleClass.unit ℂ C).out, k, ((SimpleClass.mk k).out)ᘁ]) ∧
    Nontrivial (𝟙_ C ⟶ tensorWord
      [(SimpleClass.mk k).out, kᘁ, ((SimpleClass.unit ℂ C).out)ᘁ]) := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  obtain ⟨u⟩ := SimpleClass.nonempty_unit_out_iso ℂ (C := C)
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso k
  have key : ∀ {W : C}, (k ⊗ kᘁ ≅ W) → Nontrivial (𝟙_ C ⟶ W) := fun w =>
    ⟨η_ k kᘁ ≫ w.hom, 0, fun h => Semisimple.coevaluation_ne_zero k kᘁ (id_nonzero k)
      ((cancel_mono w.hom).1 (h.trans Limits.zero_comp.symm))⟩
  have d : (kᘁ : C) ≅ ((SimpleClass.mk k).out)ᘁ :=
    rightDualIso inferInstance (exactPairingCongrLeft e.symm)
  have d' : 𝟙_ C ≅ ((SimpleClass.unit ℂ C).out)ᘁ :=
    rightDualIso (exactPairingCongrLeft u) inferInstance
  exact ⟨key ((λ_ _).symm ≪≫ (u.symm ⊗ᵢ (Iso.refl k ⊗ᵢ (d ≪≫ (ρ_ _).symm)))),
    key (e.symm ⊗ᵢ ((ρ_ _).symm ≪≫ (Iso.refl _ ⊗ᵢ (d' ≪≫ (ρ_ _).symm))))⟩

/-- **The label of the hole.**  Let the holes have the labels `k` and `kᘁ`. If a homeomorphism which
carries the first seam to the second acts by a scalar then `k` is the unit. -/
theorem nonempty_iso_unit {k : C} (hk : Simple k) (hl : l X.leftHole = k)
    (hr : l X.rightHole = kᘁ) (h : DiscHomeo (_root_.Equiv.refl T.index)) {c : ℂ} (hc : c ≠ 0)
    (hmap : ∀ x : (τ.space T).obj l, τ.map (ofHomeo h) l x = c • x)
    {ρ : X.first.index ≃ X.second.index}
    {g : X.first.surface.carrier ≃ₜ X.second.surface.carrier} (hg : IsDiscHomeo ρ g)
    (h1 : ρ X.leftStart = X.rightStart) (h2 : ρ X.rightEnd = X.leftEnd)
    (hkeep : ∀ j, ρ (X.glueFirst.keep j) = X.glueSecond.keep j)
    (hgl : ∀ x ∈ X.first.body, h.1 (X.glueFirst.toFun x) = X.glueSecond.toFun (g x)) :
    Nonempty (k ≅ 𝟙_ C) := by
  classical
  set u := SimpleClass.unit ℂ C
  set κ := SimpleClass.mk k
  suffices hu : κ = u by
    obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso k
    obtain ⟨e'⟩ := SimpleClass.nonempty_unit_out_iso ℂ (C := C)
    exact ⟨e.symm ≪≫ eqToIso (congrArg SimpleClass.out hu) ≪≫ e'⟩
  by_contra hne
  -- a vector with these labels
  obtain ⟨f⟩ := nonempty_component_equiv X τ l u κ
  rw [hl, hr] at f
  obtain ⟨h3, h4⟩ := nontrivial_hom_unit k
  obtain ⟨z, hz⟩ := exists_ne (0 : (𝟙_ C ⟶ tensorWord [u.out, k, (κ.out)ᘁ]) ⊗[ℂ]
    (𝟙_ C ⟶ tensorWord [κ.out, kᘁ, (u.out)ᘁ]))
  let y : (τ.space X.first).obj (X.glueFirst.labels u.out (u.out)ᘁ l) :=
    (τ.glueIso X.closeSecond _).symm (DirectSum.lof ℂ _ (fun j => (τ.space X.both).obj
      (X.closeSecond.labels j.out (j.out)ᘁ (X.glueFirst.labels u.out (u.out)ᘁ l))) κ (f.symm z))
  let x : (τ.space T).obj l := (τ.glueIso X.glueFirst l).symm (DirectSum.lof ℂ _
    (fun i => (τ.space X.first).obj (X.glueFirst.labels i.out (i.out)ᘁ l)) u y)
  have hx : component X τ x u κ ≠ 0 := by
    rw [component, LinearEquiv.apply_symm_apply, DirectSum.lof_eq_of, DirectSum.of_eq_same,
      LinearEquiv.apply_symm_apply, DirectSum.lof_eq_of, DirectSum.of_eq_same]
    exact (LinearEquiv.map_ne_zero_iff _).2 hz
  have hx' : τ.glueIso X.glueFirst l x κ = 0 := by
    rw [LinearEquiv.apply_symm_apply, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hne]
  -- its components at the second seam
  have hlab : X.glueFirst.labels κ.out (κ.out)ᘁ l =
      fun j => X.glueSecond.labels κ.out (κ.out)ᘁ l (ρ j) := funext fun j => by
    rcases keep_cases X.glueFirst j with ⟨m, rfl⟩ | rfl | rfl
    · rw [labels_keep, hkeep, labels_keep]
    · rw [labels_fst, h1, labels_fst]
    · rw [labels_snd, h2, labels_snd]
  have hmove := τ.glueIso_map X.glueFirst X.glueSecond (ofHomeo ⟨g, hg⟩) (ofHomeo h) g h.1
    ⟨hg, rfl⟩ ⟨h.2, rfl⟩ hgl h1 h2 hkeep rfl l κ hlab x
  have hs : τ.glueIso X.glueSecond l x κ = 0 := by
    have h5 : c • τ.glueIso X.glueSecond l x κ = τ.map (ofHomeo ⟨g, hg⟩) _
        ((τ.space X.first).map (eqToHom hlab) (τ.glueIso X.glueFirst l x κ)) := by
      refine Eq.trans ?_ hmove
      rw [hmap, map_smul]
      rfl
    rw [hx', map_zero, map_zero] at h5
    exact (smul_eq_zero.1 h5).resolve_left hc
  have h6 : τ.glueIso X.closeFirst _ (τ.glueIso X.glueSecond l x κ) u = 0 := by
    rw [hs]
    exact DFunLike.congr_fun (τ.glueIso X.closeFirst _).map_zero u
  exact hx ((FGModuleCat.isoToLinearEquiv ((τ.space X.both).mapIso
    (eqToIso (labels_comm X u.out (u.out)ᘁ κ.out (κ.out)ᘁ l)))).map_eq_zero_iff.1
      ((component_comm X τ x u κ).trans h6))

end Unit

end StatementNotions.HoledTorus

end
