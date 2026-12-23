/-
The homeomorphism between a handle followed by a reversed handle and the same in the other order.
-/
import Canon.Lemmas.Bordism.FundamentalCycleGluing
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Bijective.Exchange.Map
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Quotient

/-!
# The exchange homeomorphism

A reversed handle space followed by a handle space over one surface `U` is the cylinder over `U`
of the heights `[0, 2]` with one pair of bottom caps and one pair of top caps identified.  The
fold carries it onto the folded cylinder, so it is homeomorphic to the space of the other order,
and on the ends the homeomorphism is the identity of the glued surfaces read in the models.

## Main definitions

* `BordismPresentation.ModularFunctor.backForth`: the map of the cylinder onto the first space.
* `BordismPresentation.ModularFunctor.foldedMap`: the map of the cylinder onto the second.

## Main results

* `BordismPresentation.ModularFunctor.ExchangeData.exists_homeomorph`.
-/

open scoped Manifold ContDiff
open BordismB BordismB.ParametrizedSurface Metric Set Function

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The cylinder of heights `[0, 2]`, downwards by `p` up to the height `1` and by `p'` from
there on. -/
def backForth {F Z : Type*} (p p' : F × ℝ → Z) (x : F × ℝ) : Z :=
  if x.2 ≤ 1 then p (x.1, 1 - x.2) else p' (x.1, x.2 - 1)

variable {U S₁ S₂ T : ParametrizedSurface} {a c b d : U.index} {b₁ d₁ : S₁.index}
  {a₂ c₂ : S₂.index} {G₁ : Gluing U a c S₁} {G₁₂ : Gluing S₁ b₁ d₁ T} {G₂ : Gluing U b d S₂}
  {G₂₁ : Gluing S₂ a₂ c₂ T} {X : SmoothModel U} {X₁ Y₁ : SmoothModel S₁}
  {X₂ Y₂ : SmoothModel S₂} {Y : SmoothModel T}
  {B₁ : BordismB X.surface Y₁.surface} {B₂ : BordismB X.surface Y₂.surface}
  {B₁₂ : BordismB X₁.surface Y.surface} {B₂₁ : BordismB X₂.surface Y.surface}
  {Z : BordismB Y₁.surface Y₂.surface} {Z' : BordismB X₁.surface X₂.surface}
  {k₁ : (BordismB.reverse B₁).carrier → Z.carrier} {k₂ : B₂.carrier → Z.carrier}
  {j₁ : B₁₂.carrier → Z'.carrier} {j₂ : (BordismB.reverse B₂₁).carrier → Z'.carrier}
  {p₁ : X.surface.carrier × ℝ → B₁.carrier} {p₂ : X.surface.carrier × ℝ → B₂.carrier}
  {q₁ : X₁.surface.carrier × ℝ → B₁₂.carrier} {q₂ : X₂.surface.carrier × ℝ → B₂₁.carrier}
  {r : ℝ}

/-- The data of an exchange: the reversed handle space of `G₁` followed by that of `G₂`, and the
handle space of `G₁₂` followed by the reversed one of `G₂₁`, for a commutative square of gluings
with the circles of one pair in the place of those of the other, and planes about all discs. -/
structure ExchangeData (G₁ : Gluing U a c S₁) (G₁₂ : Gluing S₁ b₁ d₁ T) (G₂ : Gluing U b d S₂)
    (G₂₁ : Gluing S₂ a₂ c₂ T) (D : U.index → ℂ → U.surface.carrier)
    (k₁ : (BordismB.reverse B₁).carrier → Z.carrier) (k₂ : B₂.carrier → Z.carrier)
    (j₁ : B₁₂.carrier → Z'.carrier) (j₂ : (BordismB.reverse B₂₁).carrier → Z'.carrier)
    (p₁ : X.surface.carrier × ℝ → B₁.carrier) (p₂ : X.surface.carrier × ℝ → B₂.carrier)
    (q₁ : X₁.surface.carrier × ℝ → B₁₂.carrier) (q₂ : X₂.surface.carrier × ℝ → B₂₁.carrier)
    (r : ℝ) : Prop where
  /-- The planes are open. -/
  isOpenEmbedding : ∀ i, Topology.IsOpenEmbedding (D i)
  /-- They continue the discs. -/
  eqOn_disc : ∀ i, EqOn (D i) (U.disc i) (closedBall 0 1)
  /-- They are disjoint. -/
  disjoint : Pairwise fun i j => Disjoint (range (D i)) (range (D j))
  /-- The circles kept twice are the same. -/
  keep_keep : ∀ k, G₁.keep (G₁₂.keep k) = G₂.keep (G₂₁.keep k)
  /-- The square of gluing maps commutes. -/
  toFun_toFun : ∀ x ∈ U.body, G₁₂.toFun (G₁.toFun x) = G₂₁.toFun (G₂.toFun x)
  keep_b₁ : G₁.keep b₁ = b
  keep_d₁ : G₁.keep d₁ = d
  keep_a₂ : G₂.keep a₂ = a
  keep_c₂ : G₂.keep c₂ = c
  gluing : BordismB.IsGluing (BordismB.reverse B₁) B₂ Z k₁ k₂
  gluing' : BordismB.IsGluing B₁₂ (BordismB.reverse B₂₁) Z' j₁ j₂
  map₁ : IsHandleMap G₁ X Y₁ B₁ p₁ r
  map₂ : IsHandleMap G₂ X Y₂ B₂ p₂ r
  map₁₂ : IsHandleMap G₁₂ X₁ Y B₁₂ q₁ r
  map₂₁ : IsHandleMap G₂₁ X₂ Y B₂₁ q₂ r

/-- The map of the cylinder over the model of `U` through the fold. -/
def foldedMap (G₁ : Gluing U a c S₁) (G₂ : Gluing U b d S₂) (D : U.index → ℂ → U.surface.carrier)
    (X₁ : SmoothModel S₁) (X₂ : SmoothModel S₂) {W : Type*} (p : X₁.surface.carrier × ℝ → W)
    (p' : X₂.surface.carrier × ℝ → W) (x : X.surface.carrier × ℝ) : W :=
  piecesMap G₁ G₂ X₁ X₂ p p' (foldSurface D a c b d (X.homeo.symm x.1, x.2))

variable {D : U.index → ℂ → U.surface.carrier}

namespace ExchangeData

variable (h : ExchangeData G₁ G₁₂ G₂ G₂₁ D k₁ k₂ j₁ j₂ p₁ p₂ q₁ q₂ r)
include h

theorem ne_b_a : b ≠ a := h.keep_b₁ ▸ (keep_ne_glued G₁ b₁).1
theorem ne_b_c : b ≠ c := h.keep_b₁ ▸ (keep_ne_glued G₁ b₁).2
theorem ne_d_a : d ≠ a := h.keep_d₁ ▸ (keep_ne_glued G₁ d₁).1
theorem ne_d_c : d ≠ c := h.keep_d₁ ▸ (keep_ne_glued G₁ d₁).2

/-- At the height `1` the two halves of the first space agree. -/
theorem backForth_seam (x : X.surface.carrier) : k₁ (p₁ (x, 0)) = k₂ (p₂ (x, 0)) := by
  rw [h.map₁.bottom, h.map₂.bottom]
  exact (h.gluing.eq_iff _ _).2 ⟨x, rfl, rfl⟩

omit h in
theorem backForth_of_le {x : X.surface.carrier × ℝ} (hx : x.2 ≤ 1) :
    backForth (k₁ ∘ p₁) (k₂ ∘ p₂) x = k₁ (p₁ (x.1, 1 - x.2)) :=
  if_pos hx

theorem backForth_of_ge {x : X.surface.carrier × ℝ} (hx : 1 ≤ x.2) :
    backForth (k₁ ∘ p₁) (k₂ ∘ p₂) x = k₂ (p₂ (x.1, x.2 - 1)) := by
  obtain ⟨y, s⟩ := x
  rcases (show (1 : ℝ) ≤ s from hx).eq_or_lt with rfl | hs
  · rw [backForth_of_le (x := (y, (1 : ℝ))) le_rfl]
    simpa using h.backForth_seam y
  · exact if_neg (not_le.2 hs)

/-- The first space is covered by the cylinder. -/
theorem surjOn_backForth :
    SurjOn (backForth (k₁ ∘ p₁) (k₂ ∘ p₂)) (univ ×ˢ Icc (0 : ℝ) 2) univ := by
  intro z _
  rcases (h.gluing.range_union ▸ mem_univ z : z ∈ range k₁ ∪ range k₂) with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · obtain ⟨⟨y, t⟩, ⟨-, ht⟩, rfl⟩ := h.map₁.surjOn (mem_univ w)
    refine ⟨(y, 1 - t), ⟨trivial, by show 0 ≤ 1 - t; linarith [ht.2],
      by show 1 - t ≤ 2; linarith [ht.1]⟩, ?_⟩
    rw [backForth_of_le (x := (y, 1 - t)) (by linarith [ht.1]), sub_sub_cancel]
  · obtain ⟨⟨y, t⟩, ⟨-, ht⟩, rfl⟩ := h.map₂.surjOn (mem_univ w)
    refine ⟨(y, t + 1), ⟨trivial, by show 0 ≤ t + 1; linarith [ht.1],
      by show t + 1 ≤ 2; linarith [ht.2]⟩, ?_⟩
    rw [h.backForth_of_ge (x := (y, t + 1)) (by linarith [ht.1]), add_sub_cancel_right]

/-- The map onto the first space is continuous. -/
theorem continuousOn_backForth :
    ContinuousOn (backForth (k₁ ∘ p₁) (k₂ ∘ p₂)) (univ ×ˢ Icc (0 : ℝ) 2) := by
  have hl : ContinuousOn (backForth (k₁ ∘ p₁) (k₂ ∘ p₂))
      ((univ : Set X.surface.carrier) ×ˢ Icc (0 : ℝ) 1) := by
    refine (h.gluing.continuous_left.comp_continuousOn (h.map₁.continuousOn.comp
      (continuousOn_fst.prodMk ((continuousOn_const (c := (1 : ℝ))).sub continuousOn_snd))
      fun p hp => ⟨trivial, show 0 ≤ 1 - p.2 by linarith [hp.2.2],
        show 1 - p.2 ≤ 1 by linarith [hp.2.1]⟩)).congr fun p hp => ?_
    exact backForth_of_le hp.2.2
  have hu : ContinuousOn (backForth (k₁ ∘ p₁) (k₂ ∘ p₂))
      ((univ : Set X.surface.carrier) ×ˢ Icc (1 : ℝ) 2) := by
    refine (h.gluing.continuous_right.comp_continuousOn (h.map₂.continuousOn.comp
      (continuousOn_fst.prodMk (continuousOn_snd.sub (continuousOn_const (c := (1 : ℝ)))))
      fun p hp => ⟨trivial, show 0 ≤ p.2 - 1 by linarith [hp.2.1],
        show p.2 - 1 ≤ 1 by linarith [hp.2.2]⟩)).congr fun p hp => ?_
    exact h.backForth_of_ge hp.2.1
  exact (hl.union_of_isClosed hu (isClosed_univ.prod isClosed_Icc)
    (isClosed_univ.prod isClosed_Icc)).mono fun p hp =>
      (le_total p.2 1).imp (fun h' => ⟨trivial, hp.2.1, h'⟩) fun h' => ⟨trivial, h', hp.2.2⟩

omit h in
/-- Corresponding points in a model are those in the surface. -/
theorem capPair_or_iff (X : SmoothModel U) (i j : U.index) (x y : X.surface.carrier) :
    (CapPair X i j x y ∨ CapPair X i j y x) ↔
      Corresponds U i j (X.homeo.symm x) (X.homeo.symm y) := by
  have e : ∀ {x : X.surface.carrier} {k : U.index} {z : ℂ},
      x = X.disc k z ↔ X.homeo.symm x = U.disc k z := fun {x k z} =>
    (X.homeo.symm_apply_eq).symm
  constructor
  · rintro (⟨z, hz, h1, h2⟩ | ⟨z, hz, h1, h2⟩)
    · exact ⟨z, hz, Or.inl ⟨e.1 h1, e.1 h2⟩⟩
    · exact ⟨z, hz, Or.inr ⟨e.1 h2, e.1 h1⟩⟩
  · rintro ⟨z, hz, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact Or.inl ⟨z, hz, e.2 h1, e.2 h2⟩
    · exact Or.inr ⟨z, hz, e.2 h2, e.2 h1⟩

/-- What the map onto the first space identifies. -/
theorem backForth_eq_iff {x x' : X.surface.carrier × ℝ} (hx : x.2 ∈ Icc (0 : ℝ) 2)
    (hx' : x'.2 ∈ Icc (0 : ℝ) 2) :
    backForth (k₁ ∘ p₁) (k₂ ∘ p₂) x = backForth (k₁ ∘ p₁) (k₂ ∘ p₂) x' ↔
      x = x' ∨ x.2 = 0 ∧ x'.2 = 0 ∧ Corresponds U a c (X.homeo.symm x.1) (X.homeo.symm x'.1) ∨
        x.2 = 2 ∧ x'.2 = 2 ∧ Corresponds U b d (X.homeo.symm x.1) (X.homeo.symm x'.1) := by
  obtain ⟨y, s⟩ := x
  obtain ⟨y', s'⟩ := x'
  have hmem : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 2 → s ≤ 1 → (1 - s) ∈ Icc (0 : ℝ) 1 := fun hs h =>
    ⟨by linarith, by linarith [hs.1]⟩
  have hmem' : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 2 → 1 ≤ s → (s - 1) ∈ Icc (0 : ℝ) 1 := fun hs h =>
    ⟨by linarith, by linarith [hs.2]⟩
  have hmix : ∀ {y y' s s'}, s ∈ Icc (0 : ℝ) 2 → s' ∈ Icc (0 : ℝ) 2 → s ≤ 1 → 1 ≤ s' →
      backForth (k₁ ∘ p₁) (k₂ ∘ p₂) (y, s) = backForth (k₁ ∘ p₁) (k₂ ∘ p₂) (y', s') →
      (y, s) = (y', s') := by
    intro y y' s s' hs hs' h1 h2 e
    rw [backForth_of_le (x := (y, s)) h1, h.backForth_of_ge (x := (y', s')) h2] at e
    obtain ⟨w, e1, e2⟩ := (h.gluing.eq_iff _ _).1 e
    have a1 : 1 - s = 0 := by
      by_contra hne
      exact h.map₁.notMem_range_inEnd (p := (y, 1 - s))
        ⟨lt_of_le_of_ne (hmem hs h1).1 (Ne.symm hne), (hmem hs h1).2⟩ ⟨w, e1.symm⟩
    have a2 : s' - 1 = 0 := by
      by_contra hne
      exact h.map₂.notMem_range_inEnd (p := (y', s' - 1))
        ⟨lt_of_le_of_ne (hmem' hs' h2).1 (Ne.symm hne), (hmem' hs' h2).2⟩ ⟨w, e2.symm⟩
    rw [a1, h.map₁.bottom] at e1
    rw [a2, h.map₂.bottom] at e2
    have b1 : y = w := B₁.injective_inCollar e1 |> fun h => congrArg Prod.snd h
    have b2 : y' = w := B₂.injective_inCollar e2 |> fun h => congrArg Prod.snd h
    rw [b1, b2, show s = s' by linarith]
  constructor
  · intro e
    rcases le_total s 1 with h1 | h1 <;> rcases le_total s' 1 with h2 | h2
    · rw [backForth_of_le (x := (y, s)) h1, backForth_of_le (x := (y', s')) h2] at e
      replace e := h.gluing.injective_left e
      rcases (h.map₁.eq_iff _ ⟨trivial, hmem hx h1⟩ _ ⟨trivial, hmem hx' h2⟩).1 e with
        e | ⟨e1, e2, e⟩
      · exact Or.inl (Prod.ext (congrArg Prod.fst e :)
          (sub_right_inj.1 (congrArg Prod.snd e :)))
      · exact Or.inr (Or.inl ⟨by linarith [show 1 - s = 1 from e1],
          by linarith [show 1 - s' = 1 from e2], (capPair_or_iff X a c y y').1 e⟩)
    · exact Or.inl (hmix hx hx' h1 h2 e)
    · exact Or.inl (hmix hx' hx h2 h1 e.symm).symm
    · rw [h.backForth_of_ge (x := (y, s)) h1, h.backForth_of_ge (x := (y', s')) h2] at e
      replace e := h.gluing.injective_right e
      rcases (h.map₂.eq_iff _ ⟨trivial, hmem' hx h1⟩ _ ⟨trivial, hmem' hx' h2⟩).1 e with
        e | ⟨e1, e2, e⟩
      · exact Or.inl (Prod.ext (congrArg Prod.fst e :)
          (sub_left_inj.1 (congrArg Prod.snd e :)))
      · exact Or.inr (Or.inr ⟨by linarith [show s - 1 = 1 from e1],
          by linarith [show s' - 1 = 1 from e2], (capPair_or_iff X b d y y').1 e⟩)
  · rintro (e | ⟨h1, h2, e⟩ | ⟨h1, h2, e⟩)
    · rw [e]
    · obtain rfl : s = 0 := h1
      obtain rfl : s' = 0 := h2
      rw [backForth_of_le (x := (y, (0 : ℝ))) zero_le_one,
        backForth_of_le (x := (y', (0 : ℝ))) zero_le_one, sub_zero]
      exact congrArg k₁ ((h.map₁.eq_iff (y, (1 : ℝ)) ⟨trivial, zero_le_one, le_rfl⟩ (y', (1 : ℝ))
        ⟨trivial, zero_le_one, le_rfl⟩).2 (Or.inr ⟨rfl, rfl, (capPair_or_iff X a c y y').2 e⟩))
    · obtain rfl : s = 2 := h1
      obtain rfl : s' = 2 := h2
      rw [h.backForth_of_ge (x := (y, (2 : ℝ))) one_le_two,
        h.backForth_of_ge (x := (y', (2 : ℝ))) one_le_two,
        show ((2 : ℝ) - 1) = 1 by norm_num]
      exact congrArg k₂ ((h.map₂.eq_iff (y, (1 : ℝ)) ⟨trivial, zero_le_one, le_rfl⟩ (y', (1 : ℝ))
        ⟨trivial, zero_le_one, le_rfl⟩).2 (Or.inr ⟨rfl, rfl, (capPair_or_iff X b d y y').2 e⟩))

/-- **The exchange homeomorphism.** -/
theorem exists_homeomorph : ∃ F : Z.carrier ≃ₜ Z'.carrier, ∀ x, ∀ s ∈ Icc (0 : ℝ) 2,
    F (backForth (k₁ ∘ p₁) (k₂ ∘ p₂) (x, s)) =
      foldedMap G₁ G₂ D X₁ X₂ (j₁ ∘ q₁) (j₂ ∘ q₂) (x, s) := by
  let f : X.surface.carrier × Icc (0 : ℝ) 2 → U.surface.carrier × ℝ := fun p =>
    foldSurface D a c b d (X.homeo.symm p.1, p.2)
  have hbij := bijOn_foldSurface h.isOpenEmbedding h.eqOn_disc h.disjoint h.ne_b_a h.ne_b_c
    h.ne_d_a h.ne_d_c
  have hf : Continuous f :=
    (continuous_foldSurface h.isOpenEmbedding h.disjoint).comp
      ((X.homeo.symm.continuous.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
  have hfm : ∀ p, f p ∈ foldedCylinder U a c b d := fun p => hbij.mapsTo ⟨trivial, p.2.2⟩
  obtain ⟨F, hF⟩ := exists_homeomorph_of_eq_iff
    (p := fun p : X.surface.carrier × Icc (0 : ℝ) 2 => backForth (k₁ ∘ p₁) (k₂ ∘ p₂) (p.1, p.2))
    (p' := fun p : X.surface.carrier × Icc (0 : ℝ) 2 =>
      piecesMap G₁ G₂ X₁ X₂ (j₁ ∘ q₁) (j₂ ∘ q₂) (f p))
    (h.continuousOn_backForth.comp_continuous
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)) fun p =>
        ⟨trivial, p.2.2⟩)
    ((continuousOn_piecesMap h.keep_keep h.toFun_toFun h.keep_b₁ h.keep_d₁ h.keep_a₂ h.keep_c₂
      h.gluing' h.map₁₂ h.map₂₁).comp_continuous hf hfm)
    (fun w => by
      obtain ⟨⟨x, s⟩, ⟨-, hs⟩, rfl⟩ := h.surjOn_backForth (mem_univ w)
      exact ⟨(x, ⟨s, hs⟩), rfl⟩)
    (fun w => by
      obtain ⟨u, hu, rfl⟩ := surjOn_piecesMap h.keep_keep h.toFun_toFun h.keep_b₁ h.keep_d₁
        h.keep_a₂ h.keep_c₂ h.gluing' h.map₁₂ h.map₂₁ (mem_univ w)
      obtain ⟨⟨x, s⟩, ⟨-, hs⟩, e⟩ := hbij.surjOn hu
      exact ⟨(X.homeo x, ⟨s, hs⟩), congrArg _ (by simp [f, e])⟩)
    (Homeomorph.refl _)
    (fun u v => by
      rw [h.backForth_eq_iff u.2.2 v.2.2]
      refine Iff.trans ?_ (piecesMap_eq_iff h.keep_keep h.toFun_toFun h.keep_b₁ h.keep_d₁ h.keep_a₂
        h.keep_c₂ h.gluing' h.map₁₂ h.map₂₁ (hfm _) (hfm _)).symm
      refine Iff.trans ?_ (seamRelated_foldSurface_iff h.isOpenEmbedding h.eqOn_disc h.disjoint
        h.ne_b_a h.ne_b_c h.ne_d_a h.ne_d_c u.2.2 v.2.2).symm
      simp [Prod.ext_iff])
  exact ⟨F, fun x s hs => hF (x, ⟨s, hs⟩)⟩

end ExchangeData

end BordismPresentation.ModularFunctor

end
