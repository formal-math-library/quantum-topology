import Canon.Topology.Homotopy.Puppe
import Canon.AlgebraicTopology.HomotopyLimit.Pullback

universe u

open CategoryTheory unitInterval

namespace PointedTopCat.Sanity

variable {X Y : PointedTopCat.{u}} (f : X ⟶ Y)

/-- The constant based map from the point to `(I, 1)`. -/
def constToOne : of PUnit.{1} PUnit.unit ⟶ of I 1 :=
  Under.homMk (TopCat.ofHom (ContinuousMap.const _ 1)) rfl

/-- For the constant map from the point to `(I, 1)`, the identity path `t ↦ t` (which ends at
`f(∗) = 1` and starts at `0`) is a point of `Nf`. Catches the unbased endpoint `χ(0) = f x`.
Catalogue: ht-con-mapping-path-space-based-variant. -/
theorem exists_basedMappingPathSpace_id :
    ∃ z : (basedMappingPathSpace constToOne).right, z.1.2 = ContinuousMap.id I :=
  ⟨⟨(PUnit.unit, ContinuousMap.id I), rfl⟩, rfl⟩

/-- `Nf` is homeomorphic to the unbased mapping path space `N f = {(x, β) | β(0) = f x}` by
running paths backwards: the same space, re-set up with the endpoint `1`. Catches an `Nf` with
the wrong endpoint or with an extra condition at the other end.
Catalogue: ht-con-mapping-path-space-based-variant. -/
theorem nonempty_homeomorph_mappingPathSpace :
    Nonempty ((basedMappingPathSpace f).right ≃ₜ f.right.hom.MappingPathSpace) :=
  let r : C(I, I) := ⟨σ, continuous_symm⟩
  ⟨{ toFun z := ⟨(z.1.1, z.1.2.comp r), (congrArg z.1.2 symm_zero).trans z.2⟩
     invFun w := ⟨(w.1.1, w.1.2.comp r), (congrArg w.1.2 symm_one).trans w.2⟩
     left_inv z :=
       Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun t ↦ congrArg z.1.2 (symm_symm t)))
     right_inv w :=
       Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun t ↦ congrArg w.1.2 (symm_symm t)))
     continuous_toFun := ((continuous_fst.prodMk ((ContinuousMap.continuous_precomp r).comp
       continuous_snd)).comp continuous_subtype_val).subtype_mk _
     continuous_invFun := ((continuous_fst.prodMk ((ContinuousMap.continuous_precomp r).comp
       continuous_snd)).comp continuous_subtype_val).subtype_mk _ }⟩

/-- The unit `η : X → ΩΣX` is `η(x)(t) = [x, t]` (not `[x, 1 - t]`).
Catalogue: ht-con-unit-and-counit-of-the-loop-suspension-adjunction. -/
theorem suspensionLoopAdjunction_unit_apply (x : X.right) (t : I) :
    (show Path (suspension.obj X).pt (suspension.obj X).pt from
      (suspensionLoopAdjunction.unit.app X).right.hom x) t =
      (Quot.mk _ (x, t) : (suspension.obj X).right) :=
  rfl

/-- The counit `ε : ΣΩX → X` is evaluation, `ε[χ, t] = χ(t)` (not `χ(1 - t)`).
Catalogue: ht-con-unit-and-counit-of-the-loop-suspension-adjunction. -/
theorem suspensionLoopAdjunction_counit_apply (χ : Path X.pt X.pt) (t : I) :
    (suspensionLoopAdjunction.counit.app X).right.hom (Quot.mk _ (χ, t)) = χ t :=
  rfl

/-- The map `ΣX → ΣY` of the cofiber sequence is `-Σf`, `[x, t] ↦ [f x, 1 - t]`. Catches a
sequence without the sign.
Catalogue: ht-con-cofiber-sequence-puppe-sequence. -/
theorem cofiberSequence_map_three (x : X.right) (t : I) :
    ((cofiberSequence f).map (homOfLE (by omega : 3 ≤ 4))).right.hom (Quot.mk _ (x, t)) =
      (Quot.mk _ (f.right.hom x, σ t) : (suspension.obj Y).right) :=
  rfl

/-- The map `Cf → ΣX` of the cofiber sequence is onto (it is the quotient `Cf → Cf/Y`). Catches a
constant or otherwise degenerate connecting map.
Catalogue: ht-con-cofiber-sequence-puppe-sequence. -/
theorem cofiberSequence_map_two_surjective :
    Function.Surjective ((cofiberSequence f).map (homOfLE (by omega : 2 ≤ 3))).right.hom := by
  rintro ⟨p⟩
  exact ⟨Quot.mk _ (.inl p), rfl⟩

/-- Degenerate case `X = ∗`: the cofiber of `∗ → Y` is `Y` itself, `i : Y → Cf` is a bijection.
Catches a cone glued to `Y` by extra identifications (injectivity) and an unreduced cone
(surjectivity).
Catalogue: ht-con-cofiber-sequence-puppe-sequence. -/
theorem bijective_homotopyCofiber_incl_of_punit (f : of PUnit.{u + 1} PUnit.unit ⟶ Y) :
    Function.Bijective (homotopyCofiber.incl f).right.hom := by
  have hf : f.right.hom PUnit.unit = Y.pt := ConcreteCategory.congr_hom (Under.w f) PUnit.unit
  refine ⟨fun y y' h ↦ ?_, ?_⟩
  · have := congrArg (Quot.lift (Sum.elim (fun _ ↦ Y.pt) id) (by
      rintro _ _ (x | x | t)
      · exact hf.symm
      · rfl
      · rfl)) h
    exact this
  · rintro ⟨(⟨⟨⟩, t⟩ | y)⟩
    · exact ⟨Y.pt, (Quot.sound (.basepoint t)).symm⟩
    · exact ⟨y, rfl⟩

/-- The map `Σ²X → Σ²Y` of the cofiber sequence is `Σ²f` with no flip. Catches the iterated
sign `(-Σ)²f`, which reverses both suspension coordinates.
Catalogue: ht-con-cofiber-sequence-puppe-sequence. -/
theorem cofiberSequence_map_six (x : X.right) (s t : I) :
    ((cofiberSequence f).map (homOfLE (by omega : 6 ≤ 7))).right.hom
        (Quot.mk _ (Quot.mk _ (x, s), t)) =
      (Quot.mk _ (Quot.mk _ (f.right.hom x, s), t) : (suspension.obj (suspension.obj Y)).right) :=
  rfl

/-- The map `ΩX → ΩY` of the fiber sequence is `-Ωf`, `ζ ↦ (t ↦ f(ζ(1 - t)))`. Catches a
sequence without the sign.
Catalogue: ht-con-fiber-sequence-puppe-sequence-fiber-variant. -/
theorem fiberSequence_map_three (ζ : Path X.pt X.pt) (t : I) :
    (show Path Y.pt Y.pt from
      ((fiberSequence f).map (homOfLE (by omega : 3 ≤ 4)).op).right.hom ζ) t =
      f.right.hom (ζ (σ t)) :=
  rfl

/-- The map `ΩY → Ff` of the fiber sequence is `ι(χ) = (∗, χ)`. Catches `ι` reversing the loop.
Catalogue: ht-con-fiber-sequence-puppe-sequence-fiber-variant. -/
theorem fiberSequence_map_two (χ : Path Y.pt Y.pt) :
    (show (homotopyFiber f).right from
      ((fiberSequence f).map (homOfLE (by omega : 2 ≤ 3)).op).right.hom χ).1 =
      (X.pt, (χ : C(I, Y.right))) :=
  rfl

/-- Every point of `Ff` over the basepoint of `X` lies in the image of `ι : ΩY → Ff`. Catches
an `Ff` with paths free at `0` and an `ι` into the wrong points.
Catalogue: ht-con-fiber-sequence-puppe-sequence-fiber-variant. -/
theorem exists_incl_eq_of_proj_eq (z : (homotopyFiber f).right)
    (hz : (homotopyFiber.proj f).right.hom z = X.pt) :
    ∃ χ : Path Y.pt Y.pt, (homotopyFiber.incl f).right.hom χ = z := by
  obtain ⟨⟨x, γ⟩, h0, h1⟩ := z
  obtain rfl : x = X.pt := hz
  exact ⟨⟨γ, h0, h1.trans (ConcreteCategory.congr_hom (Under.w f) PUnit.unit)⟩, rfl⟩

/-- Degenerate case `Y = ∗`: the fiber of `X → ∗` is `X × Ω∗`, `π : Ff → X` is a bijection.
Catches the strict fiber in place of `Ff` (surjectivity).
Catalogue: ht-con-fiber-sequence-puppe-sequence-fiber-variant. -/
theorem bijective_homotopyFiber_proj_of_punit (f : X ⟶ of PUnit.{u + 1} PUnit.unit) :
    Function.Bijective (homotopyFiber.proj f).right.hom := by
  refine ⟨fun z z' h ↦ ?_, fun x ↦ ⟨⟨(x, .const I PUnit.unit), rfl, rfl⟩, rfl⟩⟩
  exact Subtype.ext (Prod.ext h (ContinuousMap.ext fun _ ↦ rfl))

/-- `η(x, γ)(t) = i(γ(2t))` for `t ≤ 1/2`. Catches the two halves of `η` in the other order.
Catalogue: ht-con-comparison-maps-ff-cf-and-ff-cf. -/
theorem fiberToLoopCofiber_apply_of_le (z : (homotopyFiber f).right) (t : I)
    (ht : (t : ℝ) ≤ 1 / 2) :
    (show Path (homotopyCofiber f).pt (homotopyCofiber f).pt from
        (fiberToLoopCofiber f).right.hom z) t =
      (homotopyCofiber.incl f).right.hom
        (z.1.2 ⟨2 * t, (mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, ht⟩⟩) :=
  (Path.trans_apply _ _ t).trans (dif_pos ht)

/-- `π(η(x, γ)(t)) = [x, 2t - 1]` in `ΣX` for `t > 1/2`: the second half runs up the cone line
through `x` from its base to its apex. Catches a cone line run backwards.
Catalogue: ht-con-comparison-maps-ff-cf-and-ff-cf. -/
theorem toSuspension_fiberToLoopCofiber_apply_of_lt (z : (homotopyFiber f).right) (t : I)
    (ht : 1 / 2 < (t : ℝ)) :
    (homotopyCofiber.toSuspension f).right.hom
        ((show Path (homotopyCofiber f).pt (homotopyCofiber f).pt from
          (fiberToLoopCofiber f).right.hom z) t) =
      Quot.mk _ (z.1.1, ⟨2 * t - 1, two_mul_sub_one_mem_iff.2 ⟨ht.le, t.2.2⟩⟩) :=
  congrArg (homotopyCofiber.toSuspension f).right.hom
    ((Path.trans_apply _ _ t).trans (dif_neg (not_le.2 ht)))

/-- `ε[(x, γ), t] = η(x, γ)(t)`: `ε` is the adjoint of `η`. Catches `ε` reversing `t`.
Catalogue: ht-con-comparison-maps-ff-cf-and-ff-cf. -/
theorem suspensionFiberToCofiber_apply (z : (homotopyFiber f).right) (t : I) :
    (suspensionFiberToCofiber f).right.hom (Quot.mk _ (z, t)) =
      (show Path (homotopyCofiber f).pt (homotopyCofiber f).pt from
        (fiberToLoopCofiber f).right.hom z) t :=
  rfl

/-- The last map `A → X` of the fiber sequence of a pair is the inclusion. Catches a sequence
built on the constant map `A → X`.
Catalogue: ht-con-fiber-sequence. -/
theorem pairFiberSequence_map_zero (X : PointedTopCat.{u}) (A : Set X.right) (hA : X.pt ∈ A)
    (a : A) :
    ((pairFiberSequence X A hA).map (homOfLE (by omega : 0 ≤ 1)).op).right.hom a = (a : X.right) :=
  rfl

/-- The map `Fi → A` of the fiber sequence of a pair is the endpoint `p₁ : (a, γ) ↦ γ(1)`.
Catches a pair sequence whose paths do not end in `A` at the point they project to.
Catalogue: ht-con-fiber-sequence. -/
theorem pairFiberSequence_map_one (X : PointedTopCat.{u}) (A : Set X.right) (hA : X.pt ∈ A)
    (z : (homotopyFiber (subspaceIncl X A hA)).right) :
    (show A from ((pairFiberSequence X A hA).map (homOfLE (by omega : 1 ≤ 2)).op).right.hom z).1 =
      z.1.2 1 :=
  z.2.2.symm

end PointedTopCat.Sanity
