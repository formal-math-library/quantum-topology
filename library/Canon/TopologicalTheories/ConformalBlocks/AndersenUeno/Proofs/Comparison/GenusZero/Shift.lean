/-
The factor of two spheres of boxes depends only on the label of the glued point.
-/
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Comparison.GenusZero.Normalisation

/-!
# Factors of spheres of boxes

The factor of two spheres of boxes does not change when a disc or the cluster of the unit is glued
to either of them.  So it is periodic in the numbers of boxes, and the congruences of the box data
leave one factor for each label.

## Main results

* `FarTopology.ConformalBlocks.SkeinVacua.exists_labelFactor`: the factor of each label.
-/

noncomputable section

open CategoryTheory BordismB BordismB.MarkedSurface
open ModularFunctor (LabelSet)
open scoped TensorProduct DirectSum Manifold ContDiff

namespace FarTopology.ConformalBlocks.SkeinVacua

variable {Λ : Type}

/-- A standard sphere with two further labels. -/
theorem exists_isSphere_twoLabels (β μ ν : Λ) (n : ℕ) :
    ∃ (X : Labeled Λ) (i j : X.toMarkedSurface.points), i ≠ j ∧ IsSphere X.toMarkedSurface ∧
      X.label i = μ ∧ X.label j = ν ∧ (∀ x, x ≠ i → x ≠ j → X.label x = β) ∧
        X.toMarkedSurface.points.card = n + 2 := by
  refine ⟨standardLabeled (Fin.cons μ (Fin.cons ν fun _ : Fin n => β)),
    standardNumbering (n + 2) 0, standardNumbering (n + 2) 1,
    fun h => Fin.zero_ne_one ((standardNumbering (n + 2)).injective h), isSphere_markedSphere _ _,
    standardLabeled_label _ _, standardLabeled_label _ _, fun x hi hj => ?_,
    card_points_standardSphere _⟩
  obtain ⟨k, rfl⟩ := (standardNumbering (n + 2)).surjective x
  rw [standardLabeled_label]
  obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 fun h => hi (congrArg _ h)
  rw [Fin.cons_succ]
  obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 fun h => hj (congrArg _ (congrArg Fin.succ h))
  exact Fin.cons_succ _ _ _

variable [LabelSet Λ] [Finite Λ] {β : Λ} {V W : BordismB.ModularFunctor Λ}
  {J : ∀ X : Labeled Λ, V.obj X →ₗ[ℂ] W.obj X}

/-- One glueing decides the factor of all glueings of two pointed spheres. -/
theorem hasFactor_of_isPairCompatible (hJ : IsSphereFamily J) {A B Z A' B' : Labeled Λ}
    {a : A.toMarkedSurface.points} {b : B.toMarkedSurface.points}
    {a' : A'.toMarkedSurface.points} {b' : B'.toMarkedSurface.points} {c : _}
    {G : (A.toMarkedSurface.union B.toMarkedSurface).Glueing (sumInl _ _ a) (sumInr _ _ b) c
      Z.toMarkedSurface} {h : IsPairLabelling G} {t : ℂ}
    (H : IsPairCompatible h t (J A) (J B) (J Z)) (hA : IsSphere A.toMarkedSurface)
    (hA' : IsSphere A'.toMarkedSurface) (hB : IsSphere B.toMarkedSurface)
    (hB' : IsSphere B'.toMarkedSurface) (hZ : IsSphere Z.toMarkedSurface) (f : A ⟶ A')
    (g : B ⟶ B') (hf : MapsPoint f a a') (hg : MapsPoint g b b') : HasFactor J A' a' B' b' t :=
  fun _ _ _ h' hZ' => isPairCompatible_of_hom hJ H h' hA hA' hB hB' hZ hZ' f g hf hg

/-- Isomorphic spheres have non-zero spaces together. -/
theorem nontrivial_of_hom {X Y : Labeled Λ} (f : X ⟶ Y) [Nontrivial (V.obj X)] :
    Nontrivial (V.obj Y) :=
  (bijective_map V f).injective.nontrivial

variable (hV : HasSymmetricUnion V) (hW : HasSymmetricUnion W) {D : BoxData V W β} {e : ℂˣ}
  (hJ : ∀ r, IsClusterExtension D r J) (hβ : β ≠ LabelSet.one)
  (hdisc : ∀ X q, IsSphere X.toMarkedSurface →
    HasFactor J (standardLabeled fun _ : Fin 1 => (LabelSet.one : Λ)) (standardNumbering 1 0) X q e)

include hJ hβ hdisc in
/-- One period more of boxes on the first sphere. -/
theorem exists_shift_left {A B : Labeled Λ} {a : A.toMarkedSurface.points}
    {b : B.toMarkedSurface.points} (hA : IsBoxy β A a) (hB : IsBoxy β B b)
    (hab : B.label b = LabelSet.dual (A.label a)) [Nontrivial (V.obj A)] [Nontrivial (V.obj B)]
    {t : ℂ} (H : HasFactor J A a B b t) :
    ∃ (A' : Labeled Λ) (a' : A'.toMarkedSurface.points), IsBoxy β A' a' ∧
      A'.label a' = A.label a ∧ Nontrivial (V.obj A') ∧
      A'.toMarkedSurface.points.card = A.toMarkedSurface.points.card +
        ((D.cluster LabelSet.one).toMarkedSurface.points.card - 1) ∧
      HasFactor J A' a' B b t := by
  have hJs := isSphereFamily_of_clusterExtension hJ
  have hpos := Finset.card_pos.2 ⟨_, a.2⟩
  have := D.two_le_card
  set C := standardLabeled fun _ : Fin 1 => (LabelSet.one : Λ)
  have hC : IsBoxy β C (standardNumbering 1 0) := isBoxy_unitDisc β
  have hp : C.label (standardNumbering 1 0) = LabelSet.one := standardLabeled_label _ _
  have hC1 : C.toMarkedSurface.points.card = 1 := card_points_standardSphere 1
  have := nontrivial_unitDisc V
  obtain ⟨P, i, j, hij, hP, hi, hj, hrest, hcP⟩ := exists_isSphere_twoLabels β (A.label a)
    LabelSet.one (A.toMarkedSurface.points.card - 1)
  -- the surface with one point of the unit more, under both
  obtain ⟨A₁, c₁, G₁, h₁, hA₁⟩ := exists_isPairLabelling C P hC.1 hP (standardNumbering 1 0) j
    (by rw [hp, hj, LabelSet.dual_one])
  obtain ⟨a₁, ha₁, hla₁⟩ := h₁.exists_point_inr hij
  have hA₁' : IsBoxy β A₁ a₁ := h₁.isBoxy hA₁ hC.2 (fun x h h' => hrest x h' h) ha₁
  have := card_points_of_pair h₁
  obtain ⟨f, hf⟩ := exists_hom_of_isBoxy hA hA₁' (hla₁.trans hi) (by omega)
  have : Nontrivial (V.obj A₁) := nontrivial_of_hom f
  have : Nontrivial (V.obj P) := nontrivial_of_pair_disc h₁
  obtain ⟨A', c₂, G₂, h₂, hA'⟩ :=
    exists_isPairLabelling (D.cluster LabelSet.one) P (D.isBoxy _).1 hP
    (D.point _) j (by rw [D.label_point, hj, LabelSet.dual_one])
  obtain ⟨a', ha', hla'⟩ := h₂.exists_point_inr hij
  have hA'' : IsBoxy β A' a' := h₂.isBoxy hA' (D.isBoxy _).2 (fun x h h' => hrest x h' h) ha'
  have := D.nontrivial LabelSet.one
  have hnt : Nontrivial (V.obj A') := nontrivial_of_pair h₂
  have := card_points_of_pair h₂
  obtain ⟨PB, d, K, k, hPB⟩ := exists_isPairLabelling P B hP hB.1 i b (by rw [hab, hi])
  obtain ⟨j', hj', hlj'⟩ := k.exists_point_inl hij.symm
  have hlj : PB.label j' ≠ β := by rw [hlj', hj]; exact hβ.symm
  -- over the disc
  obtain ⟨Z₁, _, _, G₃, h₃, K₁, k₁, hZ₁, hid₁⟩ :=
    exists_pairComponent_assoc hC.1 hP hB.1 hij.symm h₁ k ha₁ hj'
  have e₁ : IsPairCompatible k₁ t (J A₁) (J B) (J Z₁) := by
    obtain ⟨Z₀, _, G₀, h₀, hZ₀⟩ := exists_isPairLabelling A B hA.1 hB.1 a b hab
    exact isPairCompatible_of_hom hJs (H Z₀ _ G₀ h₀ hZ₀) k₁ hA.1 hA₁ hB.1 hB.1 hZ₀ hZ₁ f (𝟙 B) hf
      (mapsPoint_id _ _)
  have down := factor_of_line hid₁ (hJs.bijective C hC.1).injective
    (hdisc P j hP A₁ c₁ G₁ h₁ hA₁) e₁ e.ne_zero (hdisc PB j' hPB Z₁ _ G₃ h₃ hZ₁)
  -- over the cluster
  obtain ⟨Z₂, _, _, G₄, h₄, K₂, k₂, hZ₂, hid₂⟩ :=
    exists_pairComponent_assoc (D.isBoxy _).1 hP hB.1 hij.symm h₂ k ha' hj'
  obtain ⟨u, hu⟩ := exists_factor hJs D k₂ hA'' hB hZ₂
  have up := factor_of_line hid₂ (D.bijective _).injective
    ((hJ _).cluster _ P A' j c₂ G₂ h₂ hP hA' (hj.trans_ne hβ.symm) le_rfl) hu one_ne_zero
    ((hJ _).cluster _ PB Z₂ j' _ G₄ h₄ hPB hZ₂ hlj le_rfl)
  have e₂ := factor_unique down up (hJs.bijective P hP).injective (hJs.bijective B hB.1).injective
  rw [mul_div_cancel_left₀ _ e.ne_zero, one_mul, div_one] at e₂
  refine ⟨A', a', hA'', hla'.trans hi, hnt, by omega, ?_⟩
  exact e₂ ▸ hasFactor_of_isPairCompatible hJs hu hA' hA' hB.1 hB.1 hZ₂ (𝟙 _) (𝟙 _)
    (mapsPoint_id _ _)
    (mapsPoint_id _ _)

include hV hW hJ hβ hdisc in
/-- One period more of boxes on the second sphere. -/
theorem exists_shift_right {A B : Labeled Λ} {a : A.toMarkedSurface.points}
    {b : B.toMarkedSurface.points} (hA : IsBoxy β A a) (hB : IsBoxy β B b)
    (hab : B.label b = LabelSet.dual (A.label a)) [Nontrivial (V.obj A)] [Nontrivial (V.obj B)]
    {t : ℂ} (H : HasFactor J A a B b t) :
    ∃ (B' : Labeled Λ) (b' : B'.toMarkedSurface.points), IsBoxy β B' b' ∧
      B'.label b' = B.label b ∧ Nontrivial (V.obj B') ∧
      B'.toMarkedSurface.points.card = B.toMarkedSurface.points.card +
        ((D.cluster LabelSet.one).toMarkedSurface.points.card - 1) ∧
      HasFactor J A a B' b' t := by
  have hJs := isSphereFamily_of_clusterExtension hJ
  have hpos := Finset.card_pos.2 ⟨_, b.2⟩
  have := D.two_le_card
  set C := standardLabeled fun _ : Fin 1 => (LabelSet.one : Λ)
  have hC : IsBoxy β C (standardNumbering 1 0) := isBoxy_unitDisc β
  have hp : C.label (standardNumbering 1 0) = LabelSet.one := standardLabeled_label _ _
  have hC1 : C.toMarkedSurface.points.card = 1 := card_points_standardSphere 1
  have := nontrivial_unitDisc V
  obtain ⟨P, i, j, hij, hP, hi, hj, hrest, hcP⟩ := exists_isSphere_twoLabels β (B.label b)
    LabelSet.one (B.toMarkedSurface.points.card - 1)
  -- the surface with one point of the unit more, under both
  obtain ⟨B₁, c₁, G₁, h₁, hB₁⟩ := exists_isPairLabelling C P hC.1 hP (standardNumbering 1 0) j
    (by rw [hp, hj, LabelSet.dual_one])
  obtain ⟨b₁, hb₁, hlb₁⟩ := h₁.exists_point_inr hij
  have hB₁' : IsBoxy β B₁ b₁ := h₁.isBoxy hB₁ hC.2 (fun x h h' => hrest x h' h) hb₁
  have := card_points_of_pair h₁
  obtain ⟨f, hf⟩ := exists_hom_of_isBoxy hB hB₁' (hlb₁.trans hi) (by omega)
  have : Nontrivial (V.obj B₁) := nontrivial_of_hom f
  have : Nontrivial (V.obj P) := nontrivial_of_pair_disc h₁
  obtain ⟨B', c₂, G₂, h₂, hB'⟩ :=
    exists_isPairLabelling (D.cluster LabelSet.one) P (D.isBoxy _).1 hP
    (D.point _) j (by rw [D.label_point, hj, LabelSet.dual_one])
  obtain ⟨b', hb', hlb'⟩ := h₂.exists_point_inr hij
  have hB'' : IsBoxy β B' b' := h₂.isBoxy hB' (D.isBoxy _).2 (fun x h h' => hrest x h' h) hb'
  have := D.nontrivial LabelSet.one
  have hnt : Nontrivial (V.obj B') := nontrivial_of_pair h₂
  have := card_points_of_pair h₂
  obtain ⟨AP, d, K, k, hAP⟩ := exists_isPairLabelling A P hA.1 hP a i (by rw [hi, hab])
  obtain ⟨j', hj', hlj'⟩ := k.exists_point_inr hij.symm
  have hlj : AP.label j' ≠ β := by rw [hlj', hj]; exact hβ.symm
  -- over the disc
  obtain ⟨Z₁, _, _, G₃, h₃, K₁, k₁, hZ₁, hid₁⟩ :=
    exists_pairComponent_leftComm hC.1 hA.1 hP hij.symm h₁ k hb₁ hj'
  have e₁ : IsPairCompatible k₁ t (J A) (J B₁) (J Z₁) := by
    obtain ⟨Z₀, _, G₀, h₀, hZ₀⟩ := exists_isPairLabelling A B hA.1 hB.1 a b hab
    exact isPairCompatible_of_hom hJs (H Z₀ _ G₀ h₀ hZ₀) k₁ hA.1 hA.1 hB.1 hB₁ hZ₀ hZ₁ (𝟙 A) f
      (mapsPoint_id _ _) hf
  have down := factor_of_star hid₁ hV hW (hJs.bijective C hC.1).injective
    (hdisc P j hP B₁ c₁ G₁ h₁ hB₁) e₁ e.ne_zero (hdisc AP j' hAP Z₁ _ G₃ h₃ hZ₁)
  -- over the cluster
  obtain ⟨Z₂, _, _, G₄, h₄, K₂, k₂, hZ₂, hid₂⟩ :=
    exists_pairComponent_leftComm (D.isBoxy _).1 hA.1 hP hij.symm h₂ k hb' hj'
  obtain ⟨u, hu⟩ := exists_factor hJs D k₂ hA hB'' hZ₂
  have up := factor_of_star hid₂ hV hW (D.bijective _).injective
    ((hJ _).cluster _ P B' j c₂ G₂ h₂ hP hB' (hj.trans_ne hβ.symm) le_rfl) hu one_ne_zero
    ((hJ _).cluster _ AP Z₂ j' _ G₄ h₄ hAP hZ₂ hlj le_rfl)
  have e₂ := factor_unique down up (hJs.bijective A hA.1).injective (hJs.bijective P hP).injective
  rw [mul_div_cancel_left₀ _ e.ne_zero, one_mul, div_one] at e₂
  refine ⟨B', b', hB'', hlb'.trans hi, hnt, by omega, ?_⟩
  exact e₂ ▸ hasFactor_of_isPairCompatible hJs hu hA.1 hA.1 hB' hB' hZ₂ (𝟙 _) (𝟙 _)
    (mapsPoint_id _ _)
    (mapsPoint_id _ _)

include hJ hβ hdisc in
/-- The first sphere may be replaced by any other of its label. -/
theorem hasFactor_replace_left {A₀ A B : Labeled Λ} {a₀ : A₀.toMarkedSurface.points}
    {a : A.toMarkedSurface.points} {b : B.toMarkedSurface.points} (hA₀ : IsBoxy β A₀ a₀)
    (hA : IsBoxy β A a) (hB : IsBoxy β B b) (hl : A.label a = A₀.label a₀)
    (hab : B.label b = LabelSet.dual (A₀.label a₀)) [Nontrivial (V.obj A₀)] [Nontrivial (V.obj A)]
    [Nontrivial (V.obj B)] {t : ℂ} (H : HasFactor J A₀ a₀ B b t) : HasFactor J A a B b t := by
  have hJs := isSphereFamily_of_clusterExtension hJ
  set N := (D.cluster LabelSet.one).toMarkedSurface.points.card - 1
  have climb : ∀ (k : ℕ) (A₀ A : Labeled Λ) (a₀ : A₀.toMarkedSurface.points)
      (a : A.toMarkedSurface.points) (t : ℂ), IsBoxy β A₀ a₀ → IsBoxy β A a →
      A.label a = A₀.label a₀ → B.label b = LabelSet.dual (A₀.label a₀) →
      Nontrivial (V.obj A₀) →
      A.toMarkedSurface.points.card = A₀.toMarkedSurface.points.card + N * k →
      HasFactor J A₀ a₀ B b t → HasFactor J A a B b t := by
    intro k
    induction k with
    | zero =>
      intro A₀ A a₀ a t h₀ hA hl hab _ hc H
      obtain ⟨f, hf⟩ := exists_hom_of_isBoxy h₀ hA hl (by simpa using hc.symm)
      obtain ⟨Z, _, G, h, hZ⟩ := exists_isPairLabelling A₀ B h₀.1 hB.1 a₀ b hab
      exact hasFactor_of_isPairCompatible hJs (H Z _ G h hZ) h₀.1 hA.1 hB.1 hB.1 hZ f (𝟙 B) hf
        (mapsPoint_id _ _)
    | succ k ih =>
      intro A₀ A a₀ a t h₀ hA hl hab hn hc H
      obtain ⟨A', a', hA', hl', hn', hc', H'⟩ :=
        exists_shift_left hJ hβ hdisc h₀ hB hab H
      exact ih A' A a' a t hA' hA (hl.trans hl'.symm) (hl'.symm ▸ hab) hn'
        (by rw [hc', hc, Nat.mul_succ]; omega) H'
  have hc : A.toMarkedSurface.points.card ≡ A₀.toMarkedSurface.points.card [MOD N] :=
    (D.congr_card A a hA ‹_›).trans (hl ▸ (D.congr_card A₀ a₀ hA₀ ‹_›).symm)
  rcases le_total A₀.toMarkedSurface.points.card A.toMarkedSurface.points.card with h | h
  · obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' h).1 hc.symm
    exact climb k A₀ A a₀ a t hA₀ hA hl hab ‹_› (by omega) H
  · obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' h).1 hc
    obtain ⟨Z, _, G, hG, hZ⟩ := exists_isPairLabelling A B hA.1 hB.1 a b (hl.symm ▸ hab)
    obtain ⟨u, hu⟩ := exists_factor hJs D hG hA hB hZ
    have hu' := hasFactor_of_isPairCompatible hJs hu hA.1 hA.1 hB.1 hB.1 hZ (𝟙 A) (𝟙 B)
      (mapsPoint_id _ _)
      (mapsPoint_id _ _)
    have H₀ := climb k A A₀ a a₀ u hA hA₀ hl.symm (hl.symm ▸ hab) ‹_› (by omega) hu'
    obtain ⟨Z₀, _, G₀, h₀, hZ₀⟩ := exists_isPairLabelling A₀ B hA₀.1 hB.1 a₀ b hab
    rw [factor_unique (H Z₀ _ G₀ h₀ hZ₀) (H₀ Z₀ _ G₀ h₀ hZ₀) (hJs.bijective _ hA₀.1).injective
      (hJs.bijective _ hB.1).injective]
    exact hu'

include hV hW hJ hβ hdisc in
/-- The second sphere may be replaced by any other of its label. -/
theorem hasFactor_replace_right {A B₀ B : Labeled Λ} {a : A.toMarkedSurface.points}
    {b₀ : B₀.toMarkedSurface.points} {b : B.toMarkedSurface.points} (hA : IsBoxy β A a)
    (hB₀ : IsBoxy β B₀ b₀) (hB : IsBoxy β B b) (hl : B.label b = B₀.label b₀)
    (hab : B₀.label b₀ = LabelSet.dual (A.label a)) [Nontrivial (V.obj A)]
    [Nontrivial (V.obj B₀)] [Nontrivial (V.obj B)] {t : ℂ} (H : HasFactor J A a B₀ b₀ t) :
    HasFactor J A a B b t := by
  have hJs := isSphereFamily_of_clusterExtension hJ
  set N := (D.cluster LabelSet.one).toMarkedSurface.points.card - 1
  have climb : ∀ (k : ℕ) (B₀ B : Labeled Λ) (b₀ : B₀.toMarkedSurface.points)
      (b : B.toMarkedSurface.points) (t : ℂ), IsBoxy β B₀ b₀ → IsBoxy β B b →
      B.label b = B₀.label b₀ → B₀.label b₀ = LabelSet.dual (A.label a) →
      Nontrivial (V.obj B₀) →
      B.toMarkedSurface.points.card = B₀.toMarkedSurface.points.card + N * k →
      HasFactor J A a B₀ b₀ t → HasFactor J A a B b t := by
    intro k
    induction k with
    | zero =>
      intro B₀ B b₀ b t h₀ hB hl hab _ hc H
      obtain ⟨g, hg⟩ := exists_hom_of_isBoxy h₀ hB hl (by simpa using hc.symm)
      obtain ⟨Z, _, G, h, hZ⟩ := exists_isPairLabelling A B₀ hA.1 h₀.1 a b₀ hab
      exact hasFactor_of_isPairCompatible hJs (H Z _ G h hZ) hA.1 hA.1 h₀.1 hB.1 hZ (𝟙 A) g
        (mapsPoint_id _ _) hg
    | succ k ih =>
      intro B₀ B b₀ b t h₀ hB hl hab hn hc H
      obtain ⟨B', b', hB', hl', hn', hc', H'⟩ :=
        exists_shift_right hV hW hJ hβ hdisc hA h₀ hab H
      exact ih B' B b' b t hB' hB (hl.trans hl'.symm) (hl'.trans hab) hn'
        (by rw [hc', hc, Nat.mul_succ]; omega) H'
  have hc : B.toMarkedSurface.points.card ≡ B₀.toMarkedSurface.points.card [MOD N] :=
    (D.congr_card B b hB ‹_›).trans (hl ▸ (D.congr_card B₀ b₀ hB₀ ‹_›).symm)
  rcases le_total B₀.toMarkedSurface.points.card B.toMarkedSurface.points.card with h | h
  · obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' h).1 hc.symm
    exact climb k B₀ B b₀ b t hB₀ hB hl hab ‹_› (by omega) H
  · obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' h).1 hc
    obtain ⟨Z, _, G, hG, hZ⟩ := exists_isPairLabelling A B hA.1 hB.1 a b (hl.trans hab)
    obtain ⟨u, hu⟩ := exists_factor hJs D hG hA hB hZ
    have hu' := hasFactor_of_isPairCompatible hJs hu hA.1 hA.1 hB.1 hB.1 hZ (𝟙 A) (𝟙 B)
      (mapsPoint_id _ _)
      (mapsPoint_id _ _)
    have H₀ := climb k B B₀ b b₀ u hB hB₀ hl.symm (hl.trans hab) ‹_› (by omega) hu'
    obtain ⟨Z₀, _, G₀, h₀, hZ₀⟩ := exists_isPairLabelling A B₀ hA.1 hB₀.1 a b₀ hab
    rw [factor_unique (H Z₀ _ G₀ h₀ hZ₀) (H₀ Z₀ _ G₀ h₀ hZ₀) (hJs.bijective _ hA.1).injective
      (hJs.bijective _ hB₀.1).injective]
    exact hu'

include hV hW hJ hβ hdisc in
/-- **Each label has one factor** on all pairs of spheres of boxes. -/
theorem exists_labelFactor :
    ∃ u : Λ → ℂˣ, ∀ A a, IsBoxy β A a → ∀ B b, IsBoxy β B b →
      HasFactor J A a B b (u (A.label a)) := by
  have hJs := isSphereFamily_of_clusterExtension hJ
  have hex : ∀ μ, ∃ u : ℂˣ,
      HasFactor J (D.cluster μ) (D.point μ) (D.cluster (LabelSet.dual μ)) (D.point _) u := by
    intro μ
    obtain ⟨Z, _, G, h, hZ⟩ :=
      exists_isPairLabelling (D.cluster μ) (D.cluster (LabelSet.dual μ)) (D.isBoxy μ).1
      (D.isBoxy _).1 (D.point μ) (D.point _) (by rw [D.label_point, D.label_point])
    have := D.nontrivial μ
    have := D.nontrivial (LabelSet.dual μ)
    obtain ⟨u, hu⟩ := exists_factor hJs D h (D.isBoxy μ) (D.isBoxy _) hZ
    exact ⟨u, hasFactor_of_isPairCompatible hJs hu (D.isBoxy μ).1 (D.isBoxy μ).1 (D.isBoxy _).1
      (D.isBoxy _).1 hZ
      (𝟙 _) (𝟙 _) (mapsPoint_id _ _) (mapsPoint_id _ _)⟩
  choose u hu using hex
  refine ⟨u, fun A a hA B b hB Z c G h hZ => ?_⟩
  by_cases hAn : Nontrivial (V.obj A)
  swap
  · exact isPairCompatible_of_subsingleton _ _ (hJs.bijective _ hA.1).surjective
      (hJs.bijective _ hB.1).surjective _ (Or.inl (not_nontrivial_iff_subsingleton.1 hAn))
  by_cases hBn : Nontrivial (V.obj B)
  swap
  · exact isPairCompatible_of_subsingleton _ _ (hJs.bijective _ hA.1).surjective
      (hJs.bijective _ hB.1).surjective _ (Or.inr (not_nontrivial_iff_subsingleton.1 hBn))
  have := D.nontrivial (A.label a)
  have := D.nontrivial (LabelSet.dual (A.label a))
  have h₁ : HasFactor J A a (D.cluster (LabelSet.dual (A.label a))) (D.point _) (u (A.label a)) :=
    hasFactor_replace_left hJ hβ hdisc (D.isBoxy _) hA (D.isBoxy _)
      (D.label_point _).symm (by rw [D.label_point, D.label_point]) (hu _)
  exact hasFactor_replace_right hV hW hJ hβ hdisc hA (D.isBoxy _) hB
    (h.label_right.trans (D.label_point _).symm) (D.label_point _) h₁ Z c G h hZ

end FarTopology.ConformalBlocks.SkeinVacua
