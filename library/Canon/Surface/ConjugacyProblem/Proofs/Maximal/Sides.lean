/-
The sides of the regions off a pants decomposition in the group of a path transport.
-/
import Canon.Surface.ConjugacyProblem.Proofs.Maximal.Relations

/-!
# The elements of the sides

The halves of the regions and strips of the bands cover the surface.  From their potentials every
side gets an element; these have the relations of pairs of pants and generate.

## Main results

* `NormalSurfaces.Conjugacy.Pants.eq_top_of_sides`: generation.
* `NormalSurfaces.Conjugacy.Pants.exists_pantsRelations`: the elements.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff unitInterval

namespace NormalSurfaces.Conjugacy

namespace Pants

open Canon Canon.PantsChart

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {P : SimpleDiagram (𝓡 2) F} {b : Fin P.numComponents → ℝ × ℝ → F}

variable {G : Type*} [Group G] {τ : PathTransport F G} {u : ℝ × ℝ → G}

/-- A strip of a band shorter than the period is an open piece with a potential. -/
theorem exists_strip_potential {e : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e)
    (hu : ∀ {q q' : ℝ × ℝ} (γ : Path q q'),
      τ.toFun (γ.map he.contMDiff.continuous) = (u q)⁻¹ * u q') (a : ℝ) (c : G) :
    IsOpen (e '' (Ioo a (a + 1) ×ˢ univ)) ∧ ∃ p : F → G,
      τ.IsPotentialOn (e '' (Ioo a (a + 1) ×ˢ univ)) p ∧
      ∀ x ∈ e '' (Ioo a (a + 1) ×ˢ univ), ∃ q, e q = x ∧ p x = c * u q := by
  set D : Set (ℝ × ℝ) := Ioo a (a + 1) ×ˢ univ
  have hD : IsOpen D := isOpen_Ioo.prod isOpen_univ
  have hopen : IsOpenMap e := he.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap
  let f : C(D, F) := ⟨fun q => e q.1, he.contMDiff.continuous.comp continuous_subtype_val⟩
  have hinj : Injective f := fun q q' h => by
    obtain ⟨h2, n, hn⟩ := he.injective_mod _ _ h
    have hq := q.2.1
    have hq' := q'.2.1
    obtain rfl : n = 0 := Int.abs_lt_one_iff.1 (by
      have : |(n : ℝ)| < 1 := abs_lt.2 ⟨by linarith [hq.2, hq'.1], by linarith [hq.1, hq'.2]⟩
      exact_mod_cast this)
    exact Subtype.ext (Prod.ext (by simpa using hn.symm) h2)
  have : Nonempty D := ⟨⟨(a + 1 / 2, 0), ⟨by linarith, by linarith⟩, trivial⟩⟩
  have hf : IsOpenEmbedding f :=
    .of_continuous_injective_isOpenMap f.continuous hinj (hopen.comp hD.isOpenMap_subtype_val)
  have hrange : f '' univ = e '' D := by
    rw [image_univ]
    exact (range_comp e Subtype.val).trans (by rw [Subtype.range_coe])
  refine ⟨hopen _ hD, fun x => c * u (invFun f x).1, ?_, fun x hx => ?_⟩
  · rw [← hrange]
    refine isPotentialOn_image τ (v := fun q : D => u q.1) hf.isEmbedding (fun q q' γ _ => ?_) c
    refine Eq.trans ?_ (hu (γ.map continuous_subtype_val))
    exact τ.toFun_congr (γ.map f.continuous) _ fun _ => rfl
  · rw [← hrange, image_univ] at hx
    exact ⟨(invFun f x).1, invFun_eq hx, rfl⟩

/-- A point of a band is in one of two strips. -/
theorem exists_strip_mem {e : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e) (q : ℝ × ℝ) :
    ∃ s : Bool,
      e q ∈ e '' (Ioo (bif s then 1 / 2 else 0) ((bif s then 1 / 2 else 0) + 1) ×ˢ univ) := by
  have hmove : e (Int.fract q.1, q.2) = e q := by
    have h : ∀ n : ℤ, e (Int.fract q.1 + n, q.2) = e (Int.fract q.1, q.2) := fun n => by
      simpa using (Periodic.int_mul (f := fun x => e (x, q.2)) (fun x => he.periodic x q.2) n)
        (Int.fract q.1)
    rw [← h ⌊q.1⌋, Int.fract_add_floor]
  rcases (Int.fract_nonneg q.1).lt_or_eq with h | h
  · exact ⟨false, (Int.fract q.1, q.2), ⟨⟨h, by simpa using Int.fract_lt_one q.1⟩, trivial⟩, hmove⟩
  · refine ⟨true, (1, q.2), ⟨⟨by norm_num, by norm_num⟩, trivial⟩, ?_⟩
    rw [← hmove, ← h]
    simpa using he.periodic 0 q.2

variable [IsManifold (𝓡 2) ∞ F] {m : ℕ} {Cs : Fin m → PantsChart P b}

section Generation

variable (hb : ∀ i, IsAnnularBand (𝓡 2) (b i) ∧ ∀ t, b i (t, 0) = P.component i t)
  (hbd : Pairwise (Disjoint on fun i => Set.range (b i)))
  (hC : ∀ x ∉ P.support,
    ∃! j, P.sideRegion b ((Cs j).side 0) = connectedComponentIn P.supportᶜ x)

omit [IsManifold (𝓡 2) ∞ F] in
include hb hC in
/-- Every point is in a half of a region or in a strip of a band. -/
theorem exists_piece (x : F) :
    (∃ r : Fin m × Bool, x ∈ (chartMap (Cs r.1)) '' PuncturedPlane.half r.2) ∨
    ∃ r : Fin P.numComponents × Bool, x ∈
      b r.1 '' (Ioo (bif r.2 then 1 / 2 else 0) ((bif r.2 then 1 / 2 else 0) + 1) ×ˢ univ) := by
  by_cases hx : x ∈ P.support
  · obtain ⟨i, t, rfl⟩ := mem_band_of_support hb hx
    obtain ⟨s, hs⟩ := exists_strip_mem (hb i).1 (t, 0)
    exact .inr ⟨(i, s), hs⟩
  · obtain ⟨j, z, rfl⟩ := exists_mem_region hC hx
    rcases le_total 0 z.1.im with h | h
    · exact .inl ⟨(j, true), z,
        PuncturedPlane.mem_half_of_nonneg (by simpa [PuncturedPlane.halfSign] using h), rfl⟩
    · exact .inl ⟨(j, false), z,
        PuncturedPlane.mem_half_of_nonneg (by simpa [PuncturedPlane.halfSign] using h), rfl⟩

omit [IsManifold (𝓡 2) ∞ F] in
include hb hbd hC in
/-- **Generation.** With elements of the regions, a subgroup which holds the conjugates of the
quotients of the potentials in the regions, of the periods of the bands and of the passages across
the curves is everything. -/
theorem eq_top_of_sides {H : Type*} [Group H] {τ : PathTransport F H} {x₀ : F}
    (hsur : ∀ w, ∃ γ : Path x₀ x₀, τ.toFun γ = w) {u : Fin P.numComponents → ℝ × ℝ → H}
    {c : Fin P.numComponents → H}
    (hu : ∀ i {q q' : ℝ × ℝ} (γ : Path q q'),
      τ.toFun (γ.map (hb i).1.contMDiff.continuous) = (u i q)⁻¹ * u i q')
    (hper : ∀ i (q : ℝ × ℝ) (n : ℤ), u i (q + ((n : ℝ), 0)) = c i ^ n * u i q)
    {v : Fin m → Bool → PuncturedPlane → H}
    (hv : ∀ j ε, (τ.comap (chartMap (Cs j))).IsPotentialOn (PuncturedPlane.half ε) (v j ε))
    {k : Fin P.numComponents × Bool → Fin m × Fin 3}
    (hk : ∀ p, (Cs (k p).1).side (k p).2 = p) {W : Fin P.numComponents × Bool → H}
    (hW : ∀ p, W p = endVal (Cs (k p).1) (k p).2 (v (k p).1) (u p.1)) (g : Fin m → H)
    (T : Subgroup H)
    (hgap : ∀ j z, z ∈ PuncturedPlane.half true → z ∈ PuncturedPlane.half false →
      g j * PuncturedPlane.gap (v j) z * (g j)⁻¹ ∈ T)
    (hcT : ∀ i, g (k (i, true)).1 * (W (i, true) * c i * (W (i, true))⁻¹) *
      (g (k (i, true)).1)⁻¹ ∈ T)
    (hWT : ∀ i, g (k (i, false)).1 * W (i, false) * (g (k (i, true)).1 * W (i, true))⁻¹ ∈ T) :
    T = ⊤ := by
  classical
  have : Nonempty PuncturedPlane := ⟨PuncturedPlane.origin⟩
  let S : Fin m → Subgroup H := fun j => T.comap (MulAut.conj (g j)).toMonoidHom
  have hSmem : ∀ {j x}, x ∈ S j ↔ g j * x * (g j)⁻¹ ∈ T := fun {j x} => Iff.rfl
  let str : Fin P.numComponents × Bool → Set F := fun r =>
    b r.1 '' (Ioo (bif r.2 then 1 / 2 else 0) ((bif r.2 then 1 / 2 else 0) + 1) ×ˢ univ)
  choose hstro pb hpb hpbq using fun r : Fin P.numComponents × Bool =>
    exists_strip_potential (hb r.1).1 (hu r.1) (bif r.2 then 1 / 2 else 0)
      (g (k (r.1, true)).1 * W (r.1, true))
  let pc : Fin m × Bool → F → H := fun r x =>
    g r.1 * v r.1 r.2 (invFun (chartMap (Cs r.1)) x)
  have hpc : ∀ r : Fin m × Bool, τ.IsPotentialOn
      ((chartMap (Cs r.1)) '' PuncturedPlane.half r.2) (pc r) := fun r =>
    isPotentialOn_image τ (isOpenEmbedding_chartMap (Cs r.1)).isEmbedding (hv r.1 r.2) (g r.1)
  -- chart against strip
  have hcb : ∀ r s x, x ∈ (chartMap (Cs (Prod.fst r))) '' PuncturedPlane.half r.2 → x ∈ str s →
      pc r x * (pb s x)⁻¹ ∈ T := by
    rintro ⟨j, ε⟩ ⟨i, t⟩ _ ⟨z, hz, rfl⟩ hs
    obtain ⟨q, hq, hp⟩ := hpbq (i, t) _ hs
    have hz' : (chartMap (Cs j)) z = b i q := hq.symm
    obtain ⟨hq0, l, hl⟩ := side_of_mem_region hb hbd (hz' ▸ mem_range_self z :
      b i q ∈ range (chartMap (Cs j)))
    have hpos : 0 < (Cs j).sign l * q.2 := by
      rcases hq0.lt_or_gt with h | h <;> simp [sign, hl, h, h.not_gt]
    have hkl : k (i, decide (0 < q.2)) = (j, l) :=
      (bijective_side hb hbd hC).1 ((hk _).trans hl.symm)
    have h1 : g j * (v j ε z * (u i q)⁻¹ * (W (i, decide (0 < q.2)))⁻¹) * (g j)⁻¹ ∈ T := by
      refine hSmem.1 ?_
      rw [hW, hkl]
      exact quotient_mem_coset (fun i => (hb i).1.contMDiff.continuous) (Cs j) (hv j) l
        (congrArg Prod.fst hl) (hu i) (hgap j) hpos hz' hz
    have h2 : g j * W (i, decide (0 < q.2)) * (g (k (i, true)).1 * W (i, true))⁻¹ ∈ T := by
      cases hd : decide (0 < q.2) <;> rw [hd] at hkl
      · simpa [hkl] using hWT i
      · simp [hkl]
    have := mul_mem h1 h2
    rw [hp]
    simp only [pc, leftInverse_invFun (injective_chartMap (Cs j)) z]
    convert this using 1
    group
  -- the cover
  refine eq_top_of_potentials τ
    (W := Sum.elim (fun r : Fin m × Bool => (chartMap (Cs r.1)) '' PuncturedPlane.half r.2) str)
    (p := Sum.elim pc pb) ?_ ?_ ?_ T ?_ x₀ hsur
  · rintro (r | r)
    exacts [(isOpenEmbedding_chartMap (Cs r.1)).isOpenMap _ (PuncturedPlane.isOpen_half r.2),
      hstro r]
  · intro x
    rcases exists_piece hb hC x with ⟨r, hr⟩ | ⟨r, hr⟩
    exacts [⟨.inl r, hr⟩, ⟨.inr r, hr⟩]
  · rintro (r | r)
    exacts [hpc r, hpb r]
  · rintro (⟨j, ε⟩ | r) (⟨j', ε'⟩ | r') x hx hx'
    · obtain rfl : j = j' := eq_of_mem_region hC (image_subset_range _ _ hx)
        (image_subset_range _ _ hx')
      obtain ⟨z, hz, rfl⟩ := hx
      obtain ⟨z', hz', hzz⟩ := hx'
      obtain rfl := (injective_chartMap (Cs j)) hzz
      simp only [Sum.elim_inl, pc, leftInverse_invFun (injective_chartMap (Cs j)) _]
      have := mul_inv_mem_of_gap (S := S j) (hgap j) hz hz'
      convert hSmem.1 this using 1
      group
    · exact hcb (j, ε) r' x hx hx'
    · simpa [mul_inv_rev] using inv_mem (hcb (j', ε') r x hx' hx)
    · obtain ⟨q, hq, hp⟩ := hpbq r x hx
      obtain ⟨q', hq', hp'⟩ := hpbq r' x hx'
      obtain ⟨i, t⟩ := r
      obtain ⟨i', t'⟩ := r'
      obtain rfl : i = i' := by_contra fun hne =>
        disjoint_left.1 (hbd hne) ⟨q, hq⟩ ⟨q', hq'⟩
      obtain ⟨h2, n, hn⟩ := (hb i).1.injective_mod q q' (hq.trans hq'.symm)
      obtain rfl : q' = q + ((n : ℝ), 0) := Prod.ext (by simp [hn]) (by simp [h2])
      simp only [Sum.elim_inr, hp, hp', hper]
      have hm := zpow_mem (hcT i) (-n)
      rw [← MulAut.conj_apply, ← map_zpow, MulAut.conj_apply, conj_zpow] at hm
      convert hm using 1
      group

end Generation

omit [IsManifold (𝓡 2) ∞ F] in
/-- The halves of a chart have potentials which are trivial at the middle. -/
theorem exists_chart_potentials {H : Type*} [Group H] (τ : PathTransport F H)
    (C : PantsChart P b) :
    ∃ v : Bool → PuncturedPlane → H,
      (∀ ε, (τ.comap (chartMap C)).IsPotentialOn (PuncturedPlane.half ε) (v ε)) ∧
      ∀ ε, v ε PuncturedPlane.origin = 1 := by
  choose v hv using fun ε =>
    haveI := PuncturedPlane.simplyConnectedSpace_half ε
    (τ.comap (chartMap C)).exists_isPotentialOn (PuncturedPlane.half ε)
  exact ⟨fun ε z => (v ε PuncturedPlane.origin)⁻¹ * v ε z,
    fun ε => (hv ε).const_mul _, fun ε => inv_mul_cancel _⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] in
/-- The transport round the core of a band is conjugate to the period of its potential. -/
theorem isConj_core {H : Type*} [Group H] {τ : PathTransport F H} {e : ℝ × ℝ → F}
    (he : Continuous e) {u : ℝ × ℝ → H} {c : H}
    (hu : ∀ {q q' : ℝ × ℝ} (γ : Path q q'), τ.toFun (γ.map he) = (u q)⁻¹ * u q')
    (hper : ∀ (q : ℝ × ℝ) (n : ℤ), u (q + ((n : ℝ), 0)) = c ^ n * u q) {x : F}
    (ℓ : Path x x) (hℓ : ∀ t : I, ℓ t = e ((t : ℝ), 0)) : IsConj (τ.toFun ℓ) c := by
  have hp := hper (0, 0) 1
  simp only [Prod.mk_add_mk, zero_add, Int.cast_one, zpow_one] at hp
  have hloop : τ.toFun ℓ = (u (0, 0))⁻¹ * c * u (0, 0) := by
    rw [mul_assoc, ← hp, ← hu (Path.segment ((0 : ℝ), (0 : ℝ)) (1, 0))]
    refine τ.toFun_congr _ _ fun t => (hℓ t).trans ?_
    exact congrArg e (Prod.ext (by simp [AffineMap.lineMap_apply_module])
      (by simp [AffineMap.lineMap_apply_module]))
  exact isConj_iff.2 ⟨u (0, 0), by rw [hloop]; group⟩

omit [IsManifold (𝓡 2) ∞ F] in
/-- The period of the band on an end, moved to the middle of the chart and taken to the power of
the signs, is the loop about the end. -/
theorem endVal_zpow {H : Type*} [Group H] {τ : PathTransport F H} (hbc : ∀ i, Continuous (b i))
    (C : PantsChart P b) {v : Bool → PuncturedPlane → H}
    (hv : ∀ ε, (τ.comap (chartMap C)).IsPotentialOn (PuncturedPlane.half ε) (v ε))
    (h0 : ∀ ε, v ε PuncturedPlane.origin = 1) {i : Fin P.numComponents} (l : Fin 3)
    (hi : (C.side l).1 = i) {u : ℝ × ℝ → H}
    (hu : ∀ {q q' : ℝ × ℝ} (γ : Path q q'), τ.toFun (γ.map (hbc i)) = (u q)⁻¹ * u q') {c : H}
    (hper : ∀ (q : ℝ × ℝ) (n : ℤ), u (q + ((n : ℝ), 0)) = c ^ n * u q) {η e : ℤ}
    (hη : η = 1 ∨ η = -1) (hs : η * endKind l * endTurn (C.turn l) = e) :
    (endVal C l v u * c ^ e * (endVal C l v u)⁻¹) ^ (η * endKind l) =
      ![PuncturedPlane.gap v (PuncturedPlane.realPt (-2) (by norm_num)),
        (PuncturedPlane.gap v (PuncturedPlane.realPt 2 (by norm_num)))⁻¹,
        PuncturedPlane.gap v (PuncturedPlane.realPt (-2) (by norm_num)) *
          (PuncturedPlane.gap v (PuncturedPlane.realPt 2 (by norm_num)))⁻¹] l := by
  have hkind : (η * endKind l) * (η * endKind l) = 1 := by
    rcases hη with h | h <;> fin_cases l <;> simp [h, endKind]
  rw [← endVal_conj hbc C hv h0 l hi hu hper, conj_zpow, ← zpow_mul, ← hs,
    mul_comm _ (endTurn _), mul_assoc (endTurn _), hkind, mul_one]

/-- The three loops about the ends of a chart, ordered by its sign, have product one. -/
theorem three_ends_prod {H : Type*} [Group H] {X : Fin 3 → H} {a a' : H} {η : ℤ}
    (hη : η = 1 ∨ η = -1)
    (h : ∀ l, X l ^ (η * endKind l) = ![a, a'⁻¹, a * a'⁻¹] l) :
    if η = 1 then X 0 * X 1 * X 2 = 1 else X 2 * X 1 * X 0 = 1 := by
  have h1 := h 0
  have h2 := h 1
  have h3 := h 2
  rcases hη with rfl | rfl <;> simp [endKind] at h1 h2 h3 ⊢
  · rw [h1, h2, ← h3]
    group
  · rw [inv_eq_iff_eq_inv] at h1
    rw [h1, h2, h3]
    group

/-- **The sides of the regions in the group of a transport.** When every element is the
transport of a loop, elements for the sides have the relations of pairs of pants and generate
whatever the elements of the regions, and every curve is conjugate to the element of a side or to
its inverse. -/
theorem exists_pantsRelations (o : ManifoldOrientation (𝓡 2) F)
    (hb : ∀ i, IsAnnularBand (𝓡 2) (b i) ∧ ∀ t, b i (t, 0) = P.component i t)
    (hbd : Pairwise (Disjoint on fun i => Set.range (b i)))
    (hC : ∀ x ∉ P.support,
      ∃! j, P.sideRegion b ((Cs j).side 0) = connectedComponentIn P.supportᶜ x)
    [PreconnectedSpace F] {H : Type*} [Group H] (τ : PathTransport F H) (x₀ : F)
    (hsur : ∀ w, ∃ γ : Path x₀ x₀, τ.toFun γ = w) :
    ∃ R : PantsRelations H m,
      (∀ j₀, ∀ S : Finset (Fin m), j₀ ∈ S → (∀ k, k.1 ∈ S → (R.opp k).1 ∈ S) → ∀ j, j ∈ S) ∧
      (∀ (T : Subgroup H) (g : Fin m → H),
        (∀ k, R.gaugeX g k ∈ T) → (∀ k, R.gaugeτ g k ∈ T) → T = ⊤) ∧
      ∀ i (ℓ : Path (P.component i 0) (P.component i 0)), (∀ t, ℓ t = P.component i t) →
        ∃ k, IsConj (τ.toFun ℓ) (R.x k) ∨ IsConj (τ.toFun ℓ) (R.x k)⁻¹ := by
  classical
  have : Nonempty PuncturedPlane := ⟨PuncturedPlane.origin⟩
  choose u c hu hper using fun i => exists_band_potential τ (hb i).1.contMDiff.continuous
    fun q => (hb i).1.periodic q.1 q.2
  choose v hv h0 using fun j => exists_chart_potentials τ (Cs j)
  obtain ⟨β, η, hβ, hη, hsign⟩ := exists_pantsSigns o (fun i => (hb i).1) Cs
  let e0 : Fin m × Fin 3 ≃ Fin P.numComponents × Bool :=
    Equiv.ofBijective _ (bijective_side hb hbd hC)
  have he0 : ∀ k, e0 k = (Cs k.1).side k.2 := fun k => rfl
  let flip : Fin P.numComponents × Bool → Fin P.numComponents × Bool := fun p => (p.1, !p.2)
  let W : Fin P.numComponents × Bool → H := fun p =>
    endVal (Cs (e0.symm p).1) (e0.symm p).2 (v (e0.symm p).1) (u p.1)
  let ex : Fin P.numComponents × Bool → ℤ := fun p => -(β p.1 * bandSign p.2)
  let X : Fin P.numComponents × Bool → H := fun p => W p * c p.1 ^ ex p * (W p)⁻¹
  have hex : ∀ p, ex p = 1 ∨ ex p = -1 := fun p => by
    rcases hβ p.1 with h | h <;> cases hp : p.2 <;> simp [ex, bandSign, h, hp]
  let a : Fin m → H := fun j => PuncturedPlane.gap (v j) (PuncturedPlane.realPt (-2) (by norm_num))
  let a' : Fin m → H := fun j => PuncturedPlane.gap (v j) (PuncturedPlane.realPt 2 (by norm_num))
  -- the ends of one chart
  have hends : ∀ j l, X ((Cs j).side l) ^ (η j * endKind l) =
      ![a j, (a' j)⁻¹, a j * (a' j)⁻¹] l := by
    intro j l
    have hk : e0.symm ((Cs j).side l) = (j, l) := e0.symm_apply_eq.2 (he0 (j, l)).symm
    have hW : W ((Cs j).side l) = endVal (Cs j) l (v j) (u ((Cs j).side l).1) := by
      simp only [W, hk]
    have hs : η j * endKind l * endTurn ((Cs j).turn l) = ex ((Cs j).side l) := hsign j l
    simp only [X, hW]
    exact endVal_zpow (fun i => (hb i).1.contMDiff.continuous) (Cs j) (hv j) (h0 j) l rfl
      (hu _) (hper _) (hη j) hs
  let π : Fin m → Equiv.Perm (Fin 3) := fun j => if η j = 1 then Equiv.refl _ else Fin.revPerm
  let e : Fin m × Fin 3 ≃ Fin P.numComponents × Bool :=
    ((Equiv.refl (Fin m)).prodShear π).trans e0
  have he : ∀ p, (e.symm p).1 = (e0.symm p).1 := fun p => rfl
  have hflip : ∀ p, flip (flip p) = p := fun p => by simp [flip]
  have hprod : ∀ j, X (e (j, 0)) * X (e (j, 1)) * X (e (j, 2)) = 1 := by
    intro j
    have hX : ∀ l, X (e (j, l)) = X ((Cs j).side (π j l)) := fun l => rfl
    have := three_ends_prod (hη j) (hends j)
    rcases hη j with h | h <;> simpa [hX, π, h] using this
  have hconj : ∀ p, W p * (W (flip p))⁻¹ * X (flip p) * (W p * (W (flip p))⁻¹)⁻¹ = (X p)⁻¹ := by
    rintro ⟨i, s⟩
    have : ex (i, !s) = -ex (i, s) := by cases s <;> simp [ex, bandSign]
    simp only [X, flip, this, zpow_neg]
    group
  refine ⟨{
    opp := fun k => e.symm (flip (e k))
    x := fun k => X (e k)
    τ := fun k => W (e k) * (W (flip (e k)))⁻¹
    opp_opp := fun k => by simp [hflip]
    opp_ne := fun k h => by
      have := congrArg Prod.snd (e.symm_apply_eq.1 h)
      simp [flip] at this
    prod_eq_one := hprod
    conj_eq := fun k => by simpa using hconj (e k)
    τ_opp := fun k => by simp [hflip, mul_inv_rev] }, ?_, ?_, ?_⟩
  · intro j₀ S hj₀ hS j
    refine mem_of_closed hb hbd hC (S := (S : Set (Fin m))) hj₀ (fun i s j l j' l' h h' hj => ?_) j
    have hp : ∀ {j l p}, (Cs j).side l = p → (e.symm p).1 = j := fun {j l p} hl => by
      rw [he, e0.symm_apply_eq.2 (hl.symm.trans (he0 (j, l)).symm)]
    have := hS (e.symm (i, s)) (by rw [hp h]; exact hj)
    simpa [flip, hp h'] using this
  · intro T g hgX hgτ
    have hXT : ∀ p, g (e0.symm p).1 * X p * (g (e0.symm p).1)⁻¹ ∈ T := fun p => by
      have := hgX (e.symm p)
      simpa [PantsRelations.gaugeX, he] using this
    have hj : ∀ j l, (e0.symm ((Cs j).side l)).1 = j := fun j l =>
      congrArg Prod.fst (e0.symm_apply_eq.2 (he0 (j, l)).symm : e0.symm _ = (j, l))
    have hEnd : ∀ j l, g j * ![a j, (a' j)⁻¹, a j * (a' j)⁻¹] l * (g j)⁻¹ ∈ T := fun j l => by
      rw [← hends j l, ← MulAut.conj_apply, map_zpow]
      refine zpow_mem ?_ _
      simpa [hj] using hXT ((Cs j).side l)
    refine eq_top_of_sides hb hbd hC hsur hu hper hv (k := e0.symm) e0.apply_symm_apply
      (fun _ => rfl) g T (fun j z hz hz' => ?_) (fun i => ?_) fun i => ?_
    · rcases PuncturedPlane.gap_trichotomy (hv j) (h0 j) hz hz' with h | h | h <;> rw [h]
      · exact hEnd j 0
      · exact inv_mem_iff.1 (by simpa [mul_assoc] using hEnd j 1)
      · simp
    · have := hXT (i, true)
      rcases hex (i, true) with h | h <;> simp only [X, h, zpow_one, zpow_neg] at this
      · exact this
      · exact inv_mem_iff.1 (by simpa [mul_assoc] using this)
    · have := hgτ (e.symm (i, false))
      simpa [PantsRelations.gaugeτ, flip, he, mul_inv_rev, mul_assoc] using this
  · intro i ℓ hℓ
    refine ⟨e.symm (i, true), ?_⟩
    have h1 := isConj_core (hb i).1.contMDiff.continuous (hu i) (hper i) ℓ
      fun t => (hℓ t).trans ((hb i).2 t).symm
    have h2 : IsConj (c i ^ ex (i, true)) (X (i, true)) := isConj_iff.2 ⟨W (i, true), rfl⟩
    simp only [Equiv.apply_symm_apply]
    rcases hex (i, true) with h | h <;> rw [h] at h2
    · exact .inl (h1.trans (by simpa using h2))
    · refine .inr (h1.trans ?_)
      obtain ⟨w, hw⟩ := isConj_iff.1 h2
      exact isConj_iff.2 ⟨w, by rw [← hw]; group⟩

end Pants

end NormalSurfaces.Conjugacy
