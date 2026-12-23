import Canon.Other.Proofs.Lemmas.Algebra.HandleShearPowers
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.WordSlide

/-!
# Conjugate powers of the twists followed by the slide

A map between points of the front upper quarter of the standard surface acts on the exponent sums
of the loops at them. At a marked point a power of the twists followed by the slide acts by the
power of the shears. So conjugate powers of two composites have the same turns, when they share
the least turn.

## Main definitions

* `Canon.StandardSurface.pointClassMap`: the action on the exponent sums of the loops at points.

## Main results

* `Canon.StandardSurface.range_eq_of_isConj`: conjugate powers have the same turns.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff
open Path.Homotopic.Quotient (mk)

namespace Canon.StandardSurface

open HandlebodyProfile

variable {g : ℕ} {a b c : Surface g}

/-- The loops at a point of the quarter based at the base point. -/
def basedLoop (ha : a ∈ quarter g (true, true)) :
    FundamentalGroup (Surface g) a ≃* FundamentalGroup (Surface g) (base g) :=
  MulEquiv.ofBijective (basedHom ha) (basedHom_bijective ha)

/-- A map between two points of the quarter as a map of the loops at the base point. -/
def pointAction (f : C(Surface g, Surface g)) (ha : a ∈ quarter g (true, true))
    (hb : b ∈ quarter g (true, true)) (h : f a = b) :
    FundamentalGroup (Surface g) (base g) →* FundamentalGroup (Surface g) (base g) :=
  (basedLoop hb).toMonoidHom.comp
    ((FundamentalGroup.mapOfEq f h).comp (basedLoop ha).symm.toMonoidHom)

/-- The action of a composite. -/
theorem pointAction_comp (f f' : C(Surface g, Surface g)) (ha : a ∈ quarter g (true, true))
    (hb : b ∈ quarter g (true, true)) (hc : c ∈ quarter g (true, true)) (h : f a = b)
    (h' : f' b = c) (γ : FundamentalGroup (Surface g) (base g)) :
    pointAction (f'.comp f) ha hc (by simp [h, h']) γ =
      pointAction f' hb hc h' (pointAction f ha hb h γ) := by
  subst h; subst h'
  simp only [pointAction, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.symm_apply_apply, FundamentalGroup.mapOfEq_apply]
  refine congrArg (basedLoop hc) ?_
  generalize (basedLoop ha).symm γ = q
  induction q using Path.Homotopic.Quotient.ind with | mk q => ?_
  rfl

/-- The identity acts trivially. -/
theorem pointAction_id (ha : a ∈ quarter g (true, true))
    (γ : FundamentalGroup (Surface g) (base g)) :
    pointAction (ContinuousMap.id _) ha ha (ContinuousMap.id_apply a) γ = γ := by
  simp only [pointAction, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  refine Eq.trans (congrArg (basedLoop ha) ?_) ((basedLoop ha).apply_symm_apply γ)
  generalize (basedLoop ha).symm γ = q
  induction q using Path.Homotopic.Quotient.ind with | mk q => ?_
  exact (FundamentalGroup.mapOfEq_apply _ _ _).trans (congrArg mk (Path.ext rfl))

/-- The action on the exponent sums of the loops at two points. -/
def pointClassMap (f : C(Surface g, Surface g)) (ha : a ∈ quarter g (true, true))
    (hb : b ∈ quarter g (true, true)) (h : f a = b) :
    (Fin g → ℤ × ℤ) →+ (Fin g → ℤ × ℤ) :=
  AddMonoidHom.toMultiplicative.symm
    ((Abelianization.lift ((handleClass g).comp (pointAction f ha hb h))).comp (ofExponents g))

/-- The exponent sums of the image of a loop. -/
theorem pointClassMap_handleClass (f : C(Surface g, Surface g)) (ha : a ∈ quarter g (true, true))
    (hb : b ∈ quarter g (true, true)) (h : f a = b)
    (γ : FundamentalGroup (Surface g) (base g)) :
    pointClassMap f ha hb h (handleClass g γ).toAdd =
      (handleClass g (pointAction f ha hb h γ)).toAdd := by
  show Multiplicative.toAdd (Abelianization.lift ((handleClass g).comp (pointAction f ha hb h))
    (ofExponents g (handleClass g γ))) = _
  rw [ofExponents_handleClass, Abelianization.lift_apply_of]
  rfl

/-- Every vector of exponent sums occurs. -/
theorem exists_handleClass_eq (v : Fin g → ℤ × ℤ) :
    ∃ γ, (handleClass g γ).toAdd = v :=
  (handleClass_surjective g (.ofAdd v)).imp fun _ h => congrArg Multiplicative.toAdd h

/-- The classes of composites. -/
theorem pointClassMap_comp (f f' : C(Surface g, Surface g)) (ha : a ∈ quarter g (true, true))
    (hb : b ∈ quarter g (true, true)) (hc : c ∈ quarter g (true, true)) (h : f a = b)
    (h' : f' b = c) (v : Fin g → ℤ × ℤ) :
    pointClassMap (f'.comp f) ha hc (by simp [h, h']) v =
      pointClassMap f' hb hc h' (pointClassMap f ha hb h v) := by
  obtain ⟨γ, rfl⟩ := exists_handleClass_eq v
  simp only [pointClassMap_handleClass]
  exact congrArg (fun x => (handleClass g x).toAdd) (pointAction_comp f f' ha hb hc h h' γ)

/-- Composites of maps with the same composite as others act alike. -/
theorem pointClassMap_square {e f f₁ f' : C(Surface g, Surface g)} {a' b' : Surface g}
    (ha : a ∈ quarter g (true, true)) (hb : b ∈ quarter g (true, true))
    (ha' : a' ∈ quarter g (true, true)) (hb' : b' ∈ quarter g (true, true)) (h : f a = b)
    (he : e b = b') (h₁ : f₁ a = a') (h' : f' a' = b') (hcomp : e.comp f = f'.comp f₁)
    (v : Fin g → ℤ × ℤ) :
    pointClassMap e hb hb' he (pointClassMap f ha hb h v) =
      pointClassMap f' ha' hb' h' (pointClassMap f₁ ha ha' h₁ v) := by
  rw [← pointClassMap_comp f e ha hb hb' h he, ← pointClassMap_comp f₁ f' ha ha' hb' h₁ h']
  congr 2

/-- A map with an inverse at two points acts invertibly. -/
theorem pointClassMap_pointClassMap (f f' : C(Surface g, Surface g))
    (ha : a ∈ quarter g (true, true)) (hb : b ∈ quarter g (true, true)) (h : f a = b)
    (h' : f' b = a) (hid : f'.comp f = ContinuousMap.id _) (v : Fin g → ℤ × ℤ) :
    pointClassMap f' hb ha h' (pointClassMap f ha hb h v) = v := by
  obtain ⟨γ, rfl⟩ := exists_handleClass_eq v
  simp only [pointClassMap_handleClass]
  refine congrArg (fun x => (handleClass g x).toAdd) ?_
  rw [← pointAction_comp f f' ha hb ha h h' γ]
  convert pointAction_id ha γ using 4

/-- A map that shifts the arcs by the powers of the twists shears the exponent sums at a fixed
point by that power. -/
theorem ShiftsArcs.pointClassMap_eq {f : C(Surface g, Surface g)} {Z : Set (Surface g)}
    {d : Surface g → FundamentalGroup (Surface g) (base g)} {k : ℕ → ℤ} {m : ℕ}
    (hs : ShiftsArcs f Z (⇑(loopAction (handleWord g k g) (handleWord_base k g)))^[m] d)
    (haZ : a ∈ Z) (ha : a ∈ quarter g (true, true)) (v : Fin g → ℤ × ℤ) :
    pointClassMap f ha ha (hs a haZ).1 v = (handleShear fun j : Fin g => k j)^[m] v := by
  obtain ⟨γ, rfl⟩ := exists_handleClass_eq v
  rw [pointClassMap_handleClass]
  obtain ⟨δ, rfl⟩ := (basedLoop ha).surjective γ
  have e : pointAction f ha ha (hs a haZ).1 (basedLoop ha δ) =
      basedArc ha ha (movedArc f (hs a haZ).1 (hs a haZ).1 δ.toPath) := by
    simp only [pointAction, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.symm_apply_apply, FundamentalGroup.mapOfEq_apply]
    rfl
  rw [e, (hs a haZ).2 a haZ ha ha]
  simp only [map_mul, map_inv, mul_inv_cancel_comm]
  exact handleClass_iterate_loopAction k m (basedLoop ha δ)

/-- Two composites with conjugate natural powers, one perhaps inverted, that share the least turn
have the same turns. -/
theorem range_eq_of_mk_eq (hg : 2 ≤ g) {n : ℕ} (hn : 0 < n) {k k' : ℕ → ℤ} (h0 : k 0 = k' 0)
    (hpos : 0 < k 0) (hk : ∀ j < g, k 0 ≤ k j) (hk' : ∀ j < g, k' 0 ≤ k' j) {m l : ℕ}
    (hm : m ≠ 0) (hl : l ≠ 0)
    (c : markedDiffeomorphismGroup (StandardCollar.orientation g)
      (slidePoints (g := g) (two_pos.trans_le hg) n : Set (Surface g)))
    (e : MappingClassGroup.mk _ _ (c * wordSlide hg n k ^ m * c⁻¹) =
          MappingClassGroup.mk _ _ (wordSlide hg n k') ^ l ∨
        MappingClassGroup.mk _ _ (c * (wordSlide hg n k ^ m)⁻¹ * c⁻¹) =
          MappingClassGroup.mk _ _ (wordSlide hg n k') ^ l) :
    Set.range (fun j : Fin g => k j) = Set.range (fun j : Fin g => k' j) := by
  have hsub : (slidePoints (g := g) (two_pos.trans_le hg) n : Set (Surface g)) ⊆
      quarter g (true, true) :=
    (subset_insert _ _).trans (arcEnds_subset hg n)
  obtain ⟨p, hpP⟩ : (slidePoints (g := g) (two_pos.trans_le hg) n : Set (Surface g)).Nonempty :=
    ⟨_, Finset.mem_coe.2 (mem_slidePoints.2 ⟨0, hn, rfl⟩)⟩
  obtain ⟨q, hq⟩ : ∃ q, (c : Surface g ≃ₜ Surface g) p = q := ⟨_, rfl⟩
  have hqP : q ∈ (slidePoints (g := g) (two_pos.trans_le hg) n : Set (Surface g)) := by
    have h := mem_image_of_mem (c : Surface g ≃ₜ Surface g) hpP
    rwa [c.2.2.2, hq] at h
  let γ : C(Surface g, Surface g) := ⟨(c : Surface g ≃ₜ Surface g), Homeomorph.continuous _⟩
  let γ' : C(Surface g, Surface g) :=
    ⟨(c : Surface g ≃ₜ Surface g).symm, Homeomorph.continuous _⟩
  have hγ' : γ' q = p := by rw [← hq]; exact Homeomorph.symm_apply_apply _ p
  let T : (Fin g → ℤ × ℤ) ≃+ (Fin g → ℤ × ℤ) :=
    AddEquiv.mk'
      ⟨pointClassMap γ (hsub hpP) (hsub hqP) hq,
        pointClassMap γ' (hsub hqP) (hsub hpP) hγ',
        pointClassMap_pointClassMap γ γ' _ _ _ _
          (ContinuousMap.ext fun x => Homeomorph.symm_apply_apply _ x),
        pointClassMap_pointClassMap γ' γ _ _ _ _
          (ContinuousMap.ext fun x => Homeomorph.apply_symm_apply _ x)⟩
      (map_add (pointClassMap γ (hsub hpP) (hsub hqP) hq))
  refine HandleShear.range_eq_of_conj_iterate (k := fun j : Fin g => k j)
    (k' := fun j : Fin g => k' j) (i₀ := (⟨0, by omega⟩ : Fin g))
    (i₀' := (⟨0, by omega⟩ : Fin g)) (fun j => hk j j.isLt) (fun j => hk' j j.isLt) h0 hpos
    hm hl T ?_
  have hX := shiftsArcs_of_mk_eq_pow hg k m (f := wordSlide hg n k ^ m) (map_pow _ _ _)
  have hcoe : ∀ u w : markedDiffeomorphismGroup (StandardCollar.orientation g)
      (slidePoints (g := g) (two_pos.trans_le hg) n : Set (Surface g)),
      (⟨(u : Surface g ≃ₜ Surface g), Homeomorph.continuous _⟩ : C(Surface g, Surface g)).comp
          ⟨(w : Surface g ≃ₜ Surface g), Homeomorph.continuous _⟩ =
        ⟨((u * w : markedDiffeomorphismGroup _ _) : Surface g ≃ₜ Surface g),
          Homeomorph.continuous _⟩ := fun _ _ => rfl
  have hcongr : ∀ {u w : markedDiffeomorphismGroup (StandardCollar.orientation g)
      (slidePoints (g := g) (two_pos.trans_le hg) n : Set (Surface g))}, u = w →
      (⟨(u : Surface g ≃ₜ Surface g), Homeomorph.continuous _⟩ : C(Surface g, Surface g)) =
        ⟨(w : Surface g ≃ₜ Surface g), Homeomorph.continuous _⟩ := fun h => h ▸ rfl
  rcases e with e | e
  · refine .inl fun v => ?_
    have hY := shiftsArcs_of_mk_eq_pow hg k' l e
    show pointClassMap γ _ _ _ _ = _^[l] (pointClassMap γ _ _ _ v)
    rw [← hX.pointClassMap_eq hpP (hsub hpP), ← hY.pointClassMap_eq hqP (hsub hqP)]
    refine (pointClassMap_square (hsub hpP) (hsub hqP) (hsub hpP) (hsub hqP) _ _ _ _ ?_ v).symm
    rw [show γ = ⟨(c : Surface g ≃ₜ Surface g), Homeomorph.continuous _⟩ from rfl, hcoe, hcoe]
    exact hcongr (inv_mul_cancel_right _ _)
  · refine .inr fun v => ?_
    have hY := shiftsArcs_of_mk_eq_pow hg k' l e
    show _^[l] (pointClassMap γ _ _ _ _) = pointClassMap γ _ _ _ v
    rw [← hX.pointClassMap_eq hpP (hsub hpP), ← hY.pointClassMap_eq hqP (hsub hqP),
      ← pointClassMap_comp _ γ (hsub hpP) (hsub hpP) (hsub hqP) (hX p hpP).1 hq]
    rw [← pointClassMap_comp _ _ (hsub hpP) (hsub hqP) (hsub hqP) _ (hY q hqP).1]
    congr 2
    rw [show γ = ⟨(c : Surface g ≃ₜ Surface g), Homeomorph.continuous _⟩ from rfl, hcoe, hcoe]
    exact hcongr (by group)

/-- Conjugate powers of two composites that share the least turn have the same turns. -/
theorem range_eq_of_isConj (hg : 2 ≤ g) {n : ℕ} (hn : 0 < n) {k k' : ℕ → ℤ} (h0 : k 0 = k' 0)
    (hpos : 0 < k 0) (hk : ∀ j < g, k 0 ≤ k j) (hk' : ∀ j < g, k' 0 ≤ k' j) {a b : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hconj : IsConj
      (MappingClassGroup.mk (StandardCollar.orientation g)
        (slidePoints (g := g) (two_pos.trans_le hg) n : Set (Surface g)) (wordSlide hg n k) ^ a)
      (MappingClassGroup.mk (StandardCollar.orientation g)
        (slidePoints (g := g) (two_pos.trans_le hg) n : Set (Surface g)) (wordSlide hg n k') ^ b)) :
    Set.range (fun j : Fin g => k j) = Set.range (fun j : Fin g => k' j) := by
  obtain ⟨C, hC⟩ := isConj_iff.1 hconj
  obtain ⟨c, rfl⟩ := MappingClassGroup.mk_surjective _ _ C
  refine range_eq_of_mk_eq hg hn h0 hpos hk hk' (Int.natAbs_ne_zero.2 ha)
    (Int.natAbs_ne_zero.2 hb) c ?_
  simp only [map_mul, map_inv, map_pow]
  rcases Int.natAbs_eq b with hb' | hb' <;> rcases Int.natAbs_eq a with ha' | ha' <;>
    rw [hb', ha'] at hC <;> simp only [zpow_natCast, zpow_neg] at hC
  · exact .inl hC
  · exact .inr hC
  · exact .inr (inv_injective (by simpa only [mul_inv_rev, inv_inv, mul_assoc] using hC))
  · exact .inl (inv_injective (by simpa only [mul_inv_rev, inv_inv, mul_assoc] using hC))

end Canon.StandardSurface

end
