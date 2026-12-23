import Canon.Other.Proofs.TQFT.Extended.BordismDiffeo
import Canon.Other.Proofs.TQFT.Extended.VerticalComp

/-!
# Diffeomorphisms of 2-bordisms along diffeomorphisms of their boundary bordisms

For diffeomorphisms `φ : M → M'` and `ψ : N → N'` of Moore bordisms, two 2-bordisms `S : M ⟶ N`
and `S' : M' ⟶ N'` are diffeomorphic along `φ` and `ψ` if a diffeomorphism between them is
`id × φ` at very negative and `id × ψ` at very positive heights and, far out in time at either
side, keeps heights and commutes with translation in time.

## Main definitions

* `TwoBordism.HasBoundary f C a b`: `f` restricts to `a` and `b` at the two ends of height.
* `TwoBordism.IsDiffeomorphicAlong φ ψ S S'`: the relation above, with `refl`, `symm`, `trans`
  and compatibility with vertical composition.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace Canon

namespace TwoBordism

/-- On `C`, the map `f` is `id × a` at very negative and `id × b` at very positive heights and,
far out in time, keeps heights and commutes with translation in time outwards. -/
def HasBoundary (f : SurfaceAmbient → SurfaceAmbient) (C : Set SurfaceAmbient)
    (a b : ℝ × BordismAmbient → ℝ × BordismAmbient) : Prop :=
  (∃ R, EqOn f (Prod.map id a) (C ∩ belowHeight R)) ∧
    (∃ R, EqOn f (Prod.map id b) (C ∩ aboveHeight R)) ∧
    (∃ R, ∀ p ∈ C, R < |p.2.1| → (f p).1 = p.1) ∧
    IsShiftAtEnds (fun q : SurfaceAmbient => q.2.1) (0, (1, 0)) f C

namespace HasBoundary

variable {f : SurfaceAmbient → SurfaceAmbient} {C : Set SurfaceAmbient}
  {a b : ℝ × BordismAmbient → ℝ × BordismAmbient}

theorem bottom (h : HasBoundary f C a b) :
    ∃ R, EqOn f (Prod.map id a) (C ∩ belowHeight R) :=
  h.1

theorem top (h : HasBoundary f C a b) :
    ∃ R, EqOn f (Prod.map id b) (C ∩ aboveHeight R) :=
  h.2.1

theorem height (h : HasBoundary f C a b) :
    ∃ R, ∀ p ∈ C, R < |p.2.1| → (f p).1 = p.1 :=
  h.2.2.1

theorem shift (h : HasBoundary f C a b) :
    IsShiftAtEnds (fun q : SurfaceAmbient => q.2.1) (0, (1, 0)) f C :=
  h.2.2.2

end HasBoundary

theorem hasBoundary_id (C : Set SurfaceAmbient) : HasBoundary id C id id :=
  ⟨⟨0, fun _ _ => rfl⟩, ⟨0, fun _ _ => rfl⟩, ⟨0, fun _ _ _ => rfl⟩, isShiftAtEnds_id _ _ _⟩

theorem HasBoundary.comp {f g : SurfaceAmbient → SurfaceAmbient} {C C' : Set SurfaceAmbient}
    {a b a' b' : ℝ × BordismAmbient → ℝ × BordismAmbient} (hg : HasBoundary g C' a' b')
    (hf : HasBoundary f C a b) (hC : MapsTo f C C') :
    HasBoundary (g ∘ f) C (a' ∘ a) (b' ∘ b) := by
  refine ⟨?_, ?_, ?_, hg.shift.comp hf.shift hC⟩
  · obtain ⟨R, h⟩ := hf.bottom
    obtain ⟨R', h'⟩ := hg.bottom
    refine ⟨min R R', fun p hp => ?_⟩
    have e := h ⟨hp.1, (show p.1 < min R R' from hp.2).trans_le (min_le_left _ _)⟩
    have e' := h' (x := f p) ⟨hC hp.1, by
      rw [e]; exact (show p.1 < min R R' from hp.2).trans_le (min_le_right _ _)⟩
    rw [Function.comp_apply, e', e]
    rfl
  · obtain ⟨R, h⟩ := hf.top
    obtain ⟨R', h'⟩ := hg.top
    refine ⟨max R R', fun p hp => ?_⟩
    have e := h ⟨hp.1, (le_max_left _ _).trans_lt (show max R R' < p.1 from hp.2)⟩
    have e' := h' (x := f p) ⟨hC hp.1, by
      rw [e]; exact (le_max_right _ _).trans_lt (show max R R' < p.1 from hp.2)⟩
    rw [Function.comp_apply, e', e]
    rfl
  · obtain ⟨R, h⟩ := hf.height
    obtain ⟨R', h'⟩ := hg.height
    obtain ⟨R'', h''⟩ := hf.shift R'
    refine ⟨max R R'', fun p hp hpR => ?_⟩
    have hR : R'' < |p.2.1| := (le_max_right _ _).trans_lt hpR
    have hfar : R' < |(f p).2.1| := by
      rcases lt_abs.1 hR with h | h
      · exact lt_abs.2 (Or.inl ((h'' p hp).1 h).1)
      · have := ((h'' p hp).2 (show p.2.1 < -R'' by linarith)).1
        exact lt_abs.2 (Or.inr (by linarith))
    rw [Function.comp_apply, h' _ (hC hp) hfar, h p hp ((le_max_left _ _).trans_lt hpR)]

variable {ε : Type*} [InvolutiveNeg ε] {X Y X' Y' X'' Y'' : BordismPoints ε}
  {M N P : MooreBordism X Y} {M' N' P' : MooreBordism X' Y'} {M'' N'' : MooreBordism X'' Y''}

/-- `S` and `S'` are diffeomorphic along `φ` and `ψ`: mutually inverse signed maps between them
restrict to `φ` and `ψ` and their inverses at the two ends of height and, far out in time, keep
heights and commute with translation in time. For `φ` and `ψ` the identity this is equivalence of
2-bordisms. -/
def IsDiffeomorphicAlong (φ : M.Diffeo M') (ψ : N.Diffeo N') (S : TwoBordism M N)
    (S' : TwoBordism M' N') : Prop :=
  ∃ f g : SurfaceAmbient → SurfaceAmbient,
    SignedSubmanifold.IsSignedMap f S.toSubmanifold S'.toSubmanifold ∧
    SignedSubmanifold.IsSignedMap g S'.toSubmanifold S.toSubmanifold ∧
    LeftInvOn g f S.toSubmanifold.carrier ∧ LeftInvOn f g S'.toSubmanifold.carrier ∧
    HasBoundary f S.toSubmanifold.carrier φ.toFun ψ.toFun ∧
    HasBoundary g S'.toSubmanifold.carrier φ.invFun ψ.invFun

namespace IsDiffeomorphicAlong

variable {φ φ₁ : M.Diffeo M'} {ψ ψ₁ : N.Diffeo N'} {χ : P.Diffeo P'} {S : TwoBordism M N}
  {S' : TwoBordism M' N'}

protected theorem refl (S : TwoBordism M N) :
    IsDiffeomorphicAlong (MooreBordism.Diffeo.refl M) (MooreBordism.Diffeo.refl N) S S :=
  ⟨id, id, SignedSubmanifold.isSignedMap_id _, SignedSubmanifold.isSignedMap_id _,
    fun _ _ => rfl, fun _ _ => rfl, hasBoundary_id _, hasBoundary_id _⟩

protected theorem symm (h : IsDiffeomorphicAlong φ ψ S S') :
    IsDiffeomorphicAlong φ.symm ψ.symm S' S :=
  let ⟨f, g, hf, hg, hgf, hfg, bf, bg⟩ := h
  ⟨g, f, hg, hf, hfg, hgf, bg, bf⟩

protected theorem trans {φ' : M'.Diffeo M''} {ψ' : N'.Diffeo N''} {S'' : TwoBordism M'' N''}
    (h : IsDiffeomorphicAlong φ ψ S S') (h' : IsDiffeomorphicAlong φ' ψ' S' S'') :
    IsDiffeomorphicAlong (φ.trans φ') (ψ.trans ψ') S S'' := by
  obtain ⟨f, g, hf, hg, hgf, hfg, bf, bg⟩ := h
  obtain ⟨f', g', hf', hg', hgf', hfg', bf', bg'⟩ := h'
  exact ⟨f' ∘ f, g ∘ g', hf'.comp hf, hg.comp hg',
    fun p hp => by simp [hgf' (hf.1 hp), hgf hp],
    fun p hp => by simp [hfg (hg'.1 hp), hfg' hp], bf'.comp bf hf.1, bg.comp bg' hg'.1⟩

theorem hasBoundary_congr {M N : MooreBordism X Y} {S : TwoBordism M N}
    {f : SurfaceAmbient → SurfaceAmbient} {a a' b b' : ℝ × BordismAmbient → ℝ × BordismAmbient}
    (h : HasBoundary f S.toSubmanifold.carrier a b) (ha : EqOn a a' M.toSubmanifold.carrier)
    (hb : EqOn b b' N.toSubmanifold.carrier) :
    HasBoundary f S.toSubmanifold.carrier a' b' := by
  refine ⟨?_, ?_, h.height, h.shift⟩
  · obtain ⟨R, hR⟩ := h.bottom
    obtain ⟨r, hr⟩ := S.exists_below
    refine ⟨min R r, fun p hp => ?_⟩
    have hs : p.1 < min R r := hp.2
    rw [hR ⟨hp.1, hs.trans_le (min_le_left _ _)⟩]
    exact Prod.ext rfl (ha ((hr p (hs.trans_le (min_le_right _ _))).1.1 hp.1).2)
  · obtain ⟨R, hR⟩ := h.top
    obtain ⟨r, hr⟩ := S.exists_above
    refine ⟨max R r, fun p hp => ?_⟩
    have hs : max R r < p.1 := hp.2
    rw [hR ⟨hp.1, (le_max_left _ _).trans_lt hs⟩]
    exact Prod.ext rfl (hb ((hr p ((le_max_right _ _).trans_lt hs)).1.1 hp.1).2)

/-- Only the values of the boundary diffeomorphisms on the carriers matter. -/
theorem congr (h : IsDiffeomorphicAlong φ ψ S S')
    (hφ : EqOn φ.toFun φ₁.toFun M.toSubmanifold.carrier)
    (hψ : EqOn ψ.toFun ψ₁.toFun N.toSubmanifold.carrier) :
    IsDiffeomorphicAlong φ₁ ψ₁ S S' :=
  let ⟨f, g, hf, hg, hgf, hfg, bf, bg⟩ := h
  ⟨f, g, hf, hg, hgf, hfg, hasBoundary_congr bf hφ hψ,
    hasBoundary_congr bg (MooreBordism.Diffeo.eqOn_invFun hφ)
      (MooreBordism.Diffeo.eqOn_invFun hψ)⟩

end IsDiffeomorphicAlong

theorem hasBoundary_map_id {C : Set (ℝ × BordismAmbient)}
    {a : ℝ × BordismAmbient → ℝ × BordismAmbient}
    (ha : IsShiftAtEnds Prod.fst (1, 0) a C) :
    HasBoundary (Prod.map id a) (univ ×ˢ C) a a := by
  refine ⟨⟨0, fun _ _ => rfl⟩, ⟨0, fun _ _ => rfl⟩, ⟨0, fun _ _ _ => rfl⟩, fun R' => ?_⟩
  obtain ⟨R, hR⟩ := ha R'
  refine ⟨R, fun p hp => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨h1, h2⟩ := (hR p.2 hp.2).1 h
    refine ⟨h1, fun t ht => ?_⟩
    have := h2 t ht
    exact Prod.ext (by simp) (by simpa using this)
  · obtain ⟨h1, h2⟩ := (hR p.2 hp.2).2 h
    refine ⟨h1, fun t ht => ?_⟩
    have := h2 t ht
    exact Prod.ext (by simp) (by simpa using this)

/-- The cylinders on diffeomorphic bordisms are diffeomorphic along that diffeomorphism. -/
theorem isDiffeomorphicAlong_id (φ : M.Diffeo M') :
    IsDiffeomorphicAlong φ φ (TwoBordism.id M) (TwoBordism.id M') :=
  ⟨Prod.map id φ.toFun, Prod.map id φ.invFun, φ.isSignedMap_toFun.cylinder,
    φ.isSignedMap_invFun.cylinder, fun _ hp => Prod.ext rfl (φ.left_inv hp.2),
    fun _ hp => Prod.ext rfl (φ.right_inv hp.2), hasBoundary_map_id φ.shift_toFun,
    hasBoundary_map_id φ.shift_invFun⟩

/-- Far out in time, the points of a 2-bordism are moved in time within it. -/
theorem exists_add_mem (S : TwoBordism M N) : ∃ R, ∀ p ∈ S.toSubmanifold.carrier, ∀ a : ℝ,
    (R < p.2.1 → 0 ≤ a → p + a • ((0, (1, 0)) : SurfaceAmbient) ∈ S.toSubmanifold.carrier) ∧
      (p.2.1 < -R → a ≤ 0 → p + a • ((0, (1, 0)) : SurfaceAmbient) ∈ S.toSubmanifold.carrier) := by
  obtain ⟨δ, hδ, hl⟩ := S.exists_left
  obtain ⟨R, hr⟩ := S.exists_right
  refine ⟨max R 0, fun p hp a => ⟨fun h ha => ?_, fun h ha => ?_⟩⟩
  · have hR : R < p.2.1 := (le_max_left _ _).trans_lt h
    refine (hr _ ⟨trivial, show R < (p + a • ((0, (1, 0)) : SurfaceAmbient)).2.1 by
      simp; linarith, trivial⟩).1.2 ?_
    exact ⟨trivial, trivial, by simpa using ((hr p ⟨trivial, hR, trivial⟩).1.1 hp).2.2⟩
  · have h0 : p.2.1 < δ := by linarith [le_max_right R 0]
    refine (hl _ ⟨trivial, show (p + a • ((0, (1, 0)) : SurfaceAmbient)).2.1 < δ by
      simp; linarith, trivial⟩).1.2 ?_
    exact ⟨trivial, trivial, by simpa using ((hl p ⟨trivial, h0, trivial⟩).1.1 hp).2.2⟩

theorem hasBoundary_of_eqOn_exterior (S : TwoBordism M N)
    {f : SurfaceAmbient → SurfaceAmbient} {R : ℝ}
    (hf : EqOn f id (S.toSubmanifold.carrier ∩ exterior R)) :
    HasBoundary f S.toSubmanifold.carrier id id := by
  refine ⟨⟨-R, fun p hp => ?_⟩, ⟨R, fun p hp => ?_⟩, ⟨R, fun p hp hpR => ?_⟩, fun R' => ?_⟩
  · have hs : p.1 < -R := hp.2
    exact hf ⟨hp.1, Or.inl (lt_abs.2 (Or.inr (by linarith)))⟩
  · exact hf ⟨hp.1, Or.inl (lt_abs.2 (Or.inl hp.2))⟩
  · rw [hf ⟨hp, Or.inr hpR⟩]
    rfl
  · obtain ⟨R₀, h₀⟩ := S.exists_add_mem
    refine ⟨max R₀ (max R R'), fun p hp => ?_⟩
    have h1 : R₀ ≤ max R₀ (max R R') ∧ R ≤ max R₀ (max R R') ∧ R' ≤ max R₀ (max R R') :=
      ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
        (le_max_right _ _).trans (le_max_right _ _)⟩
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have hfp : f p = p := hf ⟨hp, Or.inr (lt_abs.2 (Or.inl (by linarith)))⟩
      refine ⟨show R' < (f p).2.1 by rw [hfp]; linarith, fun a ha => ?_⟩
      rw [hfp]
      exact hf ⟨(h₀ p hp a).1 (by linarith) ha, Or.inr (lt_abs.2 (Or.inl (by simp; linarith)))⟩
    · have hfp : f p = p := hf ⟨hp, Or.inr (lt_abs.2 (Or.inr (by linarith)))⟩
      refine ⟨show (f p).2.1 < -R' by rw [hfp]; linarith, fun a ha => ?_⟩
      rw [hfp]
      exact hf ⟨(h₀ p hp a).2 (by linarith) ha, Or.inr (lt_abs.2 (Or.inr (by simp; linarith)))⟩

/-- Equivalent 2-bordisms are diffeomorphic along identities. -/
theorem IsEquivalent.isDiffeomorphicAlong {S T : TwoBordism M N} (h : IsEquivalent S T) :
    IsDiffeomorphicAlong (MooreBordism.Diffeo.refl M) (MooreBordism.Diffeo.refl N) S T :=
  let ⟨_, f, g, hf, hg, hgf, hfg, hfR, hgR⟩ := h
  ⟨f, g, hf, hg, hgf, hfg, S.hasBoundary_of_eqOn_exterior hfR, T.hasBoundary_of_eqOn_exterior hgR⟩

/-- The map which is `f` below height `k` and the translate of `g` by `c` above. -/
def glueHeights (k c : ℝ) (f g : SurfaceAmbient → SurfaceAmbient) (q : SurfaceAmbient) :
    SurfaceAmbient :=
  open scoped Classical in
  if q ∈ belowHeight k then f q else g (q - (c, 0)) + (c, 0)

variable {S : TwoBordism M N} {T : TwoBordism N P} {S' : TwoBordism M' N'}
  {T' : TwoBordism N' P'} {U : TwoBordism M P} {U' : TwoBordism M' P'}

theorem glueHeights_spec {a b d : ℝ × BordismAmbient → ℝ × BordismAmbient} {k₁ k₂ c : ℝ}
    (hk : k₁ < k₂) {f g f' g' : SurfaceAmbient → SurfaceAmbient}
    (hf : SignedSubmanifold.IsSignedMap f S.toSubmanifold S'.toSubmanifold)
    (hg : SignedSubmanifold.IsSignedMap g T.toSubmanifold T'.toSubmanifold)
    (hgf : LeftInvOn f' f S.toSubmanifold.carrier) (hgg : LeftInvOn g' g T.toSubmanifold.carrier)
    (bf : HasBoundary f S.toSubmanifold.carrier a b)
    (bg : HasBoundary g T.toSubmanifold.carrier b d)
    {R R' : ℝ} (hR : EqOn f (Prod.map id b) (S.toSubmanifold.carrier ∩ aboveHeight R))
    (hR' : EqOn g (Prod.map id b) (T.toSubmanifold.carrier ∩ belowHeight R'))
    (hRf' : ∀ q ∈ S'.toSubmanifold.carrier, k₂ ≤ q.1 → (f' q).1 = q.1)
    (hRg' : ∀ q ∈ T'.toSubmanifold.carrier, q.1 ≤ k₁ - c → (g' q).1 = q.1)
    (hk₁ : R ≤ k₁) (hk₂ : k₂ - c ≤ R')
    (hU₁ : SignedSubmanifold.AgreeOn (belowHeight k₂) U.toSubmanifold S.toSubmanifold)
    (hU₂ : SignedSubmanifold.AgreeOn (aboveHeight k₁) U.toSubmanifold (T.toSubmanifold.translate c))
    (hU₁' : SignedSubmanifold.AgreeOn (belowHeight k₂) U'.toSubmanifold S'.toSubmanifold)
    (hU₂' : SignedSubmanifold.AgreeOn (aboveHeight k₁) U'.toSubmanifold
      (T'.toSubmanifold.translate c)) :
    SignedSubmanifold.IsSignedMap (glueHeights k₂ c f g) U.toSubmanifold U'.toSubmanifold ∧
      HasBoundary (glueHeights k₂ c f g) U.toSubmanifold.carrier a d ∧
      ∀ q ∈ U.toSubmanifold.carrier,
        (q ∈ belowHeight k₂ → f q ∈ belowHeight k₂) ∧
        (q ∈ aboveHeight k₁ → g (q - (c, 0)) + (c, 0) ∈ aboveHeight k₁ ∧
          glueHeights k₂ c f g q = g (q - (c, 0)) + (c, 0)) := by
  classical
  have hmS : ∀ q ∈ U.toSubmanifold.carrier, q ∈ belowHeight k₂ → q ∈ S.toSubmanifold.carrier :=
    fun q hq h => (hU₁ q h).1.1 hq
  have hmT : ∀ q ∈ U.toSubmanifold.carrier, q ∈ aboveHeight k₁ →
      q - (c, 0) ∈ T.toSubmanifold.carrier := fun q hq h => by
    have := (T.toSubmanifold.mem_translate c q).1 ((hU₂ q h).1.1 hq)
    rwa [show q - (c, 0) = (q.1 - c, q.2) by simp [Prod.ext_iff]]
  have hlow : ∀ q ∈ U.toSubmanifold.carrier, q ∈ belowHeight k₂ → f q ∈ belowHeight k₂ := by
    intro q hq (hqk : q.1 < k₂)
    by_contra h
    have h' : k₂ ≤ (f q).1 := not_lt.1 h
    have := hRf' _ (hf.1 (hmS q hq hqk)) h'
    rw [hgf (hmS q hq hqk)] at this
    linarith
  have hhigh : ∀ q ∈ U.toSubmanifold.carrier, q ∈ aboveHeight k₁ →
      g (q - (c, 0)) + (c, 0) ∈ aboveHeight k₁ := by
    intro q hq (hqk : k₁ < q.1)
    by_contra h
    have h' : (g (q - (c, 0))).1 + c ≤ k₁ := by simpa [aboveHeight] using h
    have := hRg' _ (hg.1 (hmT q hq hqk)) (by linarith)
    rw [hgg (hmT q hq hqk)] at this
    simp only [Prod.fst_sub] at this
    linarith
  have hband : ∀ q ∈ U.toSubmanifold.carrier, q ∈ belowHeight k₂ → q ∈ aboveHeight k₁ →
      f q = g (q - (c, 0)) + (c, 0) := by
    intro q hq (h₂ : q.1 < k₂) (h₁ : k₁ < q.1)
    rw [hR ⟨hmS q hq h₂, show R < q.1 by linarith⟩,
      hR' ⟨hmT q hq h₁, show (q - (c, 0)).1 < R' by simp only [Prod.fst_sub]; linarith⟩]
    simp [Prod.ext_iff]
  have hgc : SignedSubmanifold.IsSignedMap (fun q => g (q - (c, 0)) + (c, 0))
      (T.toSubmanifold.translate c) (T'.toSubmanifold.translate c) := by
    refine ((SignedSubmanifold.isSignedMap_map (lineTranslation _ c) (subset_univ _)).comp
      (hg.comp (SignedSubmanifold.isSignedMap_map_inv (lineTranslation _ c) (subset_univ _)))).congr
        fun q _ => ?_
    show g (q - (c, 0)) + (c, 0) = ((g (q.1 - c, q.2)).1 + c, (g (q.1 - c, q.2)).2)
    rw [show q - (c, 0) = (q.1 - c, q.2) by simp [Prod.ext_iff]]
    simp [Prod.ext_iff]
  have hsigned : SignedSubmanifold.IsSignedMap (glueHeights k₂ c f g) U.toSubmanifold
      U'.toSubmanifold :=
    SignedSubmanifold.IsSignedMap.piecewise (isOpen_belowHeight k₂) (isOpen_aboveHeight k₁)
      (fun q _ => (lt_or_ge q.1 k₂).imp id fun h => hk.trans_le h) hU₁ hU₂ hU₁' hU₂' hf hgc
      (fun q hq => hlow q hq.1 hq.2) (fun q hq => hhigh q hq.1 hq.2)
      fun q hq => hband q hq.1 hq.2.1 hq.2.2
  have hglue : ∀ q ∈ U.toSubmanifold.carrier, q ∈ aboveHeight k₁ →
      glueHeights k₂ c f g q = g (q - (c, 0)) + (c, 0) := by
    intro q hq h
    unfold glueHeights
    split_ifs with h'
    · exact hband q hq h' h
    · rfl
  refine ⟨hsigned, ⟨?_, ?_, ?_, fun B => ?_⟩,
    fun q hq => ⟨hlow q hq, fun h => ⟨hhigh q hq h, hglue q hq h⟩⟩⟩
  · obtain ⟨r, hr⟩ := bf.bottom
    refine ⟨min r k₂, fun q ⟨hq, (hqr : q.1 < min r k₂)⟩ => ?_⟩
    have h2 : q.1 < k₂ := hqr.trans_le (min_le_right _ _)
    simp only [glueHeights, show q ∈ belowHeight k₂ from h2, if_true]
    exact hr ⟨hmS q hq h2, hqr.trans_le (min_le_left _ _)⟩
  · obtain ⟨r, hr⟩ := bg.top
    refine ⟨max (r + c) k₁, fun q ⟨hq, (hqr : max (r + c) k₁ < q.1)⟩ => ?_⟩
    have h1 : k₁ < q.1 := (le_max_right _ _).trans_lt hqr
    rw [hglue q hq h1, hr ⟨hmT q hq h1, show r < (q - (c, 0)).1 by
      simp only [Prod.fst_sub]; linarith [le_max_left (r + c) k₁]⟩]
    simp [Prod.ext_iff]
  · obtain ⟨r, hr⟩ := bf.height
    obtain ⟨r', hr'⟩ := bg.height
    refine ⟨max r r', fun q hq hqr => ?_⟩
    rcases lt_or_ge q.1 k₂ with h | h
    · simp only [glueHeights, show q ∈ belowHeight k₂ from h, if_true]
      exact hr q (hmS q hq h) ((le_max_left _ _).trans_lt hqr)
    · have h1 : k₁ < q.1 := hk.trans_le h
      rw [hglue q hq h1, Prod.fst_add, hr' _ (hmT q hq h1)
        (by simpa using (le_max_right _ _).trans_lt hqr)]
      simp
  · obtain ⟨r, hr⟩ := bf.shift B
    obtain ⟨r', hr'⟩ := bg.shift B
    refine ⟨max r r', fun q hq => ?_⟩
    have hrr : r ≤ max r r' ∧ r' ≤ max r r' := ⟨le_max_left _ _, le_max_right _ _⟩
    have hsame : ∀ a : ℝ, (q + a • ((0, (1, 0)) : SurfaceAmbient)) - (c, 0) =
        (q - (c, 0)) + a • ((0, (1, 0)) : SurfaceAmbient) := fun a => by abel
    have hbel : ∀ a : ℝ, (q + a • ((0, (1, 0)) : SurfaceAmbient) ∈ belowHeight k₂ ↔
        q ∈ belowHeight k₂) := fun a => by simp [belowHeight]
    rcases lt_or_ge q.1 k₂ with h | h
    · have hin : q ∈ belowHeight k₂ := h
      simp only [glueHeights, hbel, hin, if_true]
      exact ⟨fun hq' => ((hr q (hmS q hq h)).1 (by linarith)),
        fun hq' => ((hr q (hmS q hq h)).2 (by linarith))⟩
    · have hin : q ∉ belowHeight k₂ := not_lt.2 h
      have hm := hmT q hq (hk.trans_le h)
      simp only [glueHeights, hbel, hin, if_false, hsame]
      refine ⟨fun hq' => ?_, fun hq' => ?_⟩
      · obtain ⟨e1, e2⟩ := (hr' _ hm).1 (show r' < (q - (c, 0)).2.1 by simp; linarith)
        exact ⟨by simpa using e1, fun a ha => by rw [e2 a ha]; abel⟩
      · obtain ⟨e1, e2⟩ := (hr' _ hm).2 (show (q - (c, 0)).2.1 < -r' by simp; linarith)
        exact ⟨by simpa using e1, fun a ha => by rw [e2 a ha]; abel⟩

/-- Vertical composites of diffeomorphic pairs are diffeomorphic along the outer boundaries. -/
theorem IsDiffeomorphicAlong.vcomp {φ : M.Diffeo M'} {ψ : N.Diffeo N'} {χ : P.Diffeo P'}
    (hS : IsDiffeomorphicAlong φ ψ S S') (hT : IsDiffeomorphicAlong ψ χ T T')
    (hU : IsVertComp S T U) (hU' : IsVertComp S' T' U') : IsDiffeomorphicAlong φ χ U U' := by
  obtain ⟨f, f', hf, hf', hff, hff', bf, bf'⟩ := hS
  obtain ⟨g, g', hg, hg', hgg, hgg', bg, bg'⟩ := hT
  obtain ⟨R₁, hR₁⟩ := bf.top
  obtain ⟨R₁', hR₁'⟩ := bf'.top
  obtain ⟨R₂, hR₂⟩ := bg.bottom
  obtain ⟨R₂', hR₂'⟩ := bg'.bottom
  obtain ⟨b, hb⟩ := S.exists_above
  obtain ⟨b', hb'⟩ := S'.exists_above
  obtain ⟨a, ha⟩ := T.exists_below
  obtain ⟨a', ha'⟩ := T'.exists_below
  set k₁ := max (max b b') (max R₁ R₁')
  set c := k₁ + 1 - min (min a a') (min R₂ R₂')
  have hle : b ≤ k₁ ∧ b' ≤ k₁ ∧ R₁ ≤ k₁ ∧ R₁' ≤ k₁ :=
    ⟨(le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
      (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  have hc : k₁ + 1 ≤ a + c ∧ k₁ + 1 ≤ a' + c ∧ k₁ + 1 - c ≤ R₂ ∧ k₁ + 1 - c ≤ R₂' := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [c] <;>
      linarith [min_le_left (min a a') (min R₂ R₂'), min_le_right (min a a') (min R₂ R₂'),
        min_le_left a a', min_le_right a a', min_le_left R₂ R₂', min_le_right R₂ R₂']
  have hS₁ := hb.mono fun q (hq : k₁ < q.1) => hle.1.trans_lt hq
  have hS₁' := hb'.mono fun q (hq : k₁ < q.1) => hle.2.1.trans_lt hq
  have hT₁ := (agreeOn_translate_below ha c).mono
    fun q (hq : q.1 < k₁ + 1) => hq.trans_le hc.1
  have hT₁' := (agreeOn_translate_below ha' c).mono
    fun q (hq : q.1 < k₁ + 1) => hq.trans_le hc.2.1
  obtain ⟨W, hW₁, hW₂⟩ := exists_glue_heights S T (lt_add_one k₁) hS₁ hT₁
  obtain ⟨W', hW₁', hW₂'⟩ := exists_glue_heights S' T' (lt_add_one k₁) hS₁' hT₁'
  obtain ⟨hh, bh, sh⟩ := glueHeights_spec (lt_add_one k₁) hf hg hff hgg bf bg hR₁ hR₂
    (fun q hq h => by
      rw [hR₁' ⟨hq, show R₁' < q.1 by linarith⟩]; rfl)
    (fun q hq h => by
      rw [hR₂' ⟨hq, show q.1 < R₂' by linarith⟩]; rfl)
    hle.2.2.1 hc.2.2.1 hW₁ hW₂ hW₁' hW₂'
  obtain ⟨hh', bh', sh'⟩ := glueHeights_spec (lt_add_one k₁) hf' hg' hff' hgg' bf' bg' hR₁' hR₂'
    (fun q hq h => by
      rw [hR₁ ⟨hq, show R₁ < q.1 by linarith⟩]; rfl)
    (fun q hq h => by
      rw [hR₂ ⟨hq, show q.1 < R₂ by linarith⟩]; rfl)
    hle.2.2.2 hc.2.2.2 hW₁' hW₂' hW₁ hW₂
  have hWW : IsDiffeomorphicAlong φ χ W W' := by
    refine ⟨_, _, hh, hh', fun q hq => ?_, fun q hq => ?_, bh, bh'⟩
    · rcases lt_or_ge q.1 (k₁ + 1) with h | h
      · have hin : q ∈ belowHeight (k₁ + 1) := h
        simp only [glueHeights, hin, (sh q hq).1 hin, if_true]
        exact hff ((hW₁ q hin).1.1 hq)
      · have h1 : q ∈ aboveHeight k₁ := (lt_add_one k₁).trans_le h
        obtain ⟨e1, e2⟩ := (sh q hq).2 h1
        have hm := hh.1 hq
        rw [e2] at hm ⊢
        rw [((sh' _ hm).2 e1).2, add_sub_cancel_right]
        have hq' : q - (c, 0) ∈ T.toSubmanifold.carrier := by
          have := (T.toSubmanifold.mem_translate c q).1 ((hW₂ q h1).1.1 hq)
          rwa [show q - (c, 0) = (q.1 - c, q.2) by simp [Prod.ext_iff]]
        rw [hgg hq', sub_add_cancel]
    · rcases lt_or_ge q.1 (k₁ + 1) with h | h
      · have hin : q ∈ belowHeight (k₁ + 1) := h
        simp only [glueHeights, hin, (sh' q hq).1 hin, if_true]
        exact hff' ((hW₁' q hin).1.1 hq)
      · have h1 : q ∈ aboveHeight k₁ := (lt_add_one k₁).trans_le h
        obtain ⟨e1, e2⟩ := (sh' q hq).2 h1
        have hm := hh'.1 hq
        rw [e2] at hm ⊢
        rw [((sh _ hm).2 e1).2, add_sub_cancel_right]
        have hq' : q - (c, 0) ∈ T'.toSubmanifold.carrier := by
          have := (T'.toSubmanifold.mem_translate c q).1 ((hW₂' q h1).1.1 hq)
          rwa [show q - (c, 0) = (q.1 - c, q.2) by simp [Prod.ext_iff]]
        rw [hgg' hq', sub_add_cancel]
  have e₁ : IsEquivalent U W :=
    hU.isEquivalent_of_same ⟨c, k₁, k₁ + 1, lt_add_one k₁, hS₁, hT₁, hW₁, hW₂⟩
  have e₂ : IsEquivalent W' U' :=
    IsVertComp.isEquivalent_of_same ⟨c, k₁, k₁ + 1, lt_add_one k₁, hS₁', hT₁', hW₁', hW₂'⟩ hU'
  exact ((e₁.isDiffeomorphicAlong.trans hWW).trans e₂.isDiffeomorphicAlong).congr
    (fun _ _ => rfl) fun _ _ => rfl

end TwoBordism

end Canon
