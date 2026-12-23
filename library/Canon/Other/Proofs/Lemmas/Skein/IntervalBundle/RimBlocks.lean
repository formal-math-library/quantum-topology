import Canon.Other.Proofs.Lemmas.Combinatorics.ThreeBlocks
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.HalfPlaneInterleave
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.DiscChangeBasic
import Mathlib.Analysis.Complex.Basic

/-!
# The order of the points of a rim and their pairing

A disc of a window without one point of its circle is a half plane, whose edge orders the points
of the rim of a link. If the link has no crossing over the disc, the pairs of its rim do not
cross in this order. So if the edge is cut into three blocks and no pair joins two points of one
block, the pairing is determined by the points of the rim; and a pair inside an interval of the
edge gives one of neighbours there.

## Main results

* `Canon.FibreWindow.isMatching_rimPlace`
* `Canon.FibreWindow.isJoined_iff_of_blocks`
* `Canon.FibreWindow.exists_neighbour_pair`
* `Canon.FibreWindow.isJoined_iff_of_exchange`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [T2Space F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M] [T2Space M]
  {o : ManifoldOrientation J M} {p : M → F}

/-- The Cayley transform of the disc, seen in the plane, onto the right half plane. -/
private def toHalfPlane (z : ℝ × ℝ) : ℂ :=
  (⟨1 - z.2, z.1⟩ : ℂ) / ⟨1 + z.2, -z.1⟩

private lemma den_ne_zero {z : ℝ × ℝ} (h : z ≠ (0, -1)) : (⟨1 + z.2, -z.1⟩ : ℂ) ≠ 0 := fun e => by
  obtain ⟨h1, h2⟩ := Complex.ext_iff.1 e
  simp only [Complex.zero_re, Complex.zero_im] at h1 h2
  exact h (Prod.ext (by show z.1 = 0; linarith) (by show z.2 = -1; linarith))

private lemma continuousAt_toHalfPlane {z : ℝ × ℝ} (h : z ≠ (0, -1)) :
    ContinuousAt toHalfPlane z := by
  have hc : ∀ f g : ℝ × ℝ → ℝ, Continuous f → Continuous g →
      Continuous fun w => (⟨f w, g w⟩ : ℂ) := fun f g hf hg =>
    Complex.equivRealProdCLM.symm.continuous.comp (hf.prodMk hg)
  exact ((hc _ _ (by fun_prop) (by fun_prop)).continuousAt).div
    (hc _ _ (by fun_prop) (by fun_prop)).continuousAt (den_ne_zero h)

private lemma toHalfPlane_re_nonneg {z : ℝ × ℝ} (h : z.1 ^ 2 + z.2 ^ 2 ≤ 1) :
    0 ≤ (toHalfPlane z).re := by
  rw [toHalfPlane, Complex.div_re, ← add_div]
  exact div_nonneg (by simp only; nlinarith) (Complex.normSq_nonneg _)

private lemma toHalfPlane_of_circle {z : ℝ × ℝ} (h : z.1 ^ 2 + z.2 ^ 2 = 1) (h' : z ≠ (0, -1)) :
    (toHalfPlane z).re = 0 ∧ (toHalfPlane z).im = z.1 / (1 + z.2) := by
  have hb : 1 + z.2 ≠ 0 := fun e => h' (Prod.ext
    (show z.1 = 0 by nlinarith [sq_nonneg z.1]) (by show z.2 = -1; linarith))
  have hn : Complex.normSq ⟨1 + z.2, -z.1⟩ = 2 * (1 + z.2) := by
    simp only [Complex.normSq_mk]; linear_combination h
  constructor
  · rw [toHalfPlane, Complex.div_re, hn]
    field_simp
    linear_combination -h
  · rw [toHalfPlane, Complex.div_im, hn]
    field_simp
    ring

private lemma toHalfPlane_inj {z z' : ℝ × ℝ} (h : z ≠ (0, -1)) (h' : z' ≠ (0, -1))
    (e : toHalfPlane z = toHalfPlane z') : z = z' := by
  rw [toHalfPlane, toHalfPlane, div_eq_div_iff (den_ne_zero h) (den_ne_zero h'),
    Complex.ext_iff] at e
  simp only [Complex.mul_re, Complex.mul_im] at e
  exact Prod.ext (by linarith) (by linarith)

namespace FibreWindow

/-- The place on the line of the point of the surface under a point, for points over the circle of
radius one other than `(0, -1)`. -/
def rimPlace (W : FibreWindow I o p) (y : M) : ℝ :=
  (invFun W.base (p y)).1 / (1 + (invFun W.base (p y)).2)

variable {W : FibreWindow I o p} {L L' : FramedLink J M}

omit [T2Space F] [T2Space M] in
private lemma rim_coord {y : M} (hy : y ∈ W.rim L) :
    invFun W.base (p y) ∈ {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 = 1} := by
  obtain ⟨-, q, hq, rfl⟩ := hy
  rw [W.proj_space q, leftInverse_invFun W.isSurfaceWindow.2.1 (planeProj q)]
  exact hq

omit [T2Space F] [T2Space M] in
private lemma base_coord {y : M} (hy : y ∈ W.rim L) : W.base (invFun W.base (p y)) = p y :=
  invFun_eq (W.proj_mem_range_of_mem_tube (W.rim_subset L hy).2)

omit [T2Space F] [T2Space M] in
/-- Points of the rim of a link without crossing over the disc have different places. -/
lemma injOn_rimPlace (hs : W.IsSimpleOverDisc L)
    (hpole : ∀ y ∈ W.rim L, invFun W.base (p y) ≠ (0, -1)) :
    InjOn W.rimPlace (W.rim L) := by
  intro y hy z hz e
  obtain ⟨hy1, hy2⟩ := toHalfPlane_of_circle (rim_coord hy) (hpole y hy)
  obtain ⟨hz1, hz2⟩ := toHalfPlane_of_circle (rim_coord hz) (hpole z hz)
  have := toHalfPlane_inj (hpole y hy) (hpole z hz)
    (Complex.ext (hy1.trans hz1.symm) (hy2.trans (e.trans hz2.symm)))
  exact hs (W.rim_subset L hy) (W.rim_subset L hz)
    (by rw [← base_coord hy, ← base_coord hz, this])

variable (hp : Continuous p) (ht : W.IsTransverseToRim L)
include hp ht

/-- The arc from a rim point to its partner, seen in the half plane. -/
private lemma exists_path (hpole : ∀ y ∈ W.rim L, invFun W.base (p y) ≠ (0, -1)) {y : M}
    (hy : y ∈ W.rim L) :
    ∃ u : ℝ → ℂ, ContinuousOn u (Icc 0 1) ∧ (∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ (u s).re ∧
      ∃ v ∈ connectedComponentIn (L.image ∩ W.tube 1) y, invFun W.base (p v) ≠ (0, -1) ∧
        W.base (invFun W.base (p v)) = p v ∧ u s = toHalfPlane (invFun W.base (p v))) ∧
      u 0 = toHalfPlane (invFun W.base (p y)) ∧
      u 1 = toHalfPlane (invFun W.base (p (W.rimPartner L y))) := by
  obtain ⟨hpr, hpne, hjoin⟩ := W.rimPartner_spec hp ht hy
  obtain ⟨i, t₀, σ, u₁, -, hu₁, -, rfl, hend, hin, hcomp⟩ := W.exists_rimArc hp ht hy
  set γ : ℝ → M := fun u => L.curve i (t₀ + σ * u) with hγ
  have htube : ∀ u ∈ Icc 0 u₁, γ u ∈ L.image ∩ W.tube 1 := fun u hu =>
    connectedComponentIn_subset _ _ (hcomp.symm.subset ⟨u, hu, rfl⟩)
  have hplane : ∀ u ∈ Icc 0 u₁,
      invFun W.base (p (γ u)) = planeProj (W.coord L i (t₀ + σ * u)) := fun u hu => by
    have hm := W.proj_mem_range_of_mem_tube (htube u hu).2
    refine W.isSurfaceWindow.2.1 ((invFun_eq hm).trans ?_)
    rw [← W.proj_space, W.space_coord L hm]
  have hpole' : ∀ u ∈ Icc 0 u₁, invFun W.base (p (γ u)) ≠ (0, -1) := fun u hu => by
    rcases eq_or_lt_of_le hu.1 with rfl | h0
    · exact hpole _ (by simpa [hγ] using hy)
    rcases eq_or_lt_of_le hu.2 with rfl | h1
    · exact hpole _ hend
    · obtain ⟨q, hq, e⟩ := hin u ⟨h0, h1⟩
      rw [show γ u = W.space q from e.symm, W.proj_space,
        leftInverse_invFun W.isSurfaceWindow.2.1 (planeProj q)]
      intro hq'
      simp only [mem_ofPred_eq, axisDistSq] at hq
      obtain ⟨h0', h1'⟩ := Prod.ext_iff.1 hq'
      simp only [planeProj] at h0' h1'
      rw [h0', h1'] at hq
      norm_num at hq
  -- the far end is the partner
  have hlast : γ u₁ = W.rimPartner L (L.curve i t₀) := by
    obtain ⟨u, hu, e⟩ := hcomp.subset ((hjoin _ hpr).2 (Or.inr rfl))
    rcases eq_or_lt_of_le hu.1 with rfl | h0
    · exact absurd (e.symm.trans (by simp [hγ])) hpne
    rcases eq_or_lt_of_le hu.2 with rfl | h1
    · exact e
    · exact absurd (e ▸ hin u ⟨h0, h1⟩) ((W.rim_eq L).subset hpr).2
  have hmap : ∀ s ∈ Icc (0 : ℝ) 1, s * u₁ ∈ Icc 0 u₁ := fun s hs =>
    ⟨mul_nonneg hs.1 hu₁.le, mul_le_of_le_one_left hu₁.le hs.2⟩
  refine ⟨fun s => toHalfPlane (invFun W.base (p (γ (s * u₁)))), fun s hs => ?_, fun s hs => ?_,
    by simp [hγ], by simp [hlast]⟩
  · refine (continuousAt_toHalfPlane (hpole' _ (hmap s hs))).comp_continuousWithinAt
      (f := fun s => invFun W.base (p (γ (s * u₁)))) ?_
    have hc : ContinuousAt (fun s => planeProj (W.coord L i (t₀ + σ * (s * u₁)))) s :=
      contDiff_planeProj.continuous.continuousAt.comp ((W.contDiffAt_coord L
        (W.proj_mem_range_of_mem_tube (htube _ (hmap s hs)).2)).continuousAt.comp
          (f := fun s => t₀ + σ * (s * u₁)) (by fun_prop))
    exact hc.continuousWithinAt.congr (fun a ha => hplane _ (hmap a ha)) (hplane _ (hmap s hs))
  · have hmem := htube _ (hmap s hs)
    refine ⟨toHalfPlane_re_nonneg ?_, γ (s * u₁), hcomp.symm.subset ⟨_, hmap s hs, rfl⟩,
      hpole' _ (hmap s hs), invFun_eq (W.proj_mem_range_of_mem_tube hmem.2), rfl⟩
    obtain ⟨q, hq, e⟩ := hmem.2
    rw [← e, W.proj_space, leftInverse_invFun W.isSurfaceWindow.2.1 (planeProj q)]
    simpa [axisDistSq, planeProj] using hq

/-- Without crossing over the disc the pairs of the rim do not cross in the order of the edge. -/
theorem isMatching_rimPlace (hs : W.IsSimpleOverDisc L)
    (hpole : ∀ y ∈ W.rim L, invFun W.base (p y) ≠ (0, -1))
    {f : W.rimPlace '' W.rim L →
      W.rimPlace '' W.rim L}
    (hf : ∀ y (hy : y ∈ W.rim L), (f ⟨_, mem_image_of_mem _ hy⟩ : ℝ) =
      W.rimPlace (W.rimPartner L y)) :
    ThreeBlocks.IsMatching f := by
  have hinj := injOn_rimPlace hs hpole
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, y, hy, rfl⟩
    have hy' := (W.rimPartner_spec hp ht hy).1
    rw [show f ⟨_, mem_image_of_mem _ hy⟩ = ⟨_, mem_image_of_mem _ hy'⟩ from Subtype.ext (hf y hy)]
    exact Subtype.ext ((hf _ hy').trans (by rw [W.rimPartner_rimPartner hp ht hy]))
  · rintro ⟨_, y, hy, rfl⟩ e
    exact (W.rimPartner_spec hp ht hy).2.1
      (hinj (W.rimPartner_spec hp ht hy).1 hy ((hf y hy).symm.trans (congrArg Subtype.val e)))
  rintro ⟨_, y, hy, rfl⟩ ⟨_, z, hz, rfl⟩ h1 h2 h3
  rw [← Subtype.coe_lt_coe] at h1 h2 h3
  rw [hf y hy] at h2 h3
  rw [hf z hz] at h3
  obtain ⟨hyr, -, -⟩ := W.rimPartner_spec hp ht hy
  obtain ⟨hzr, -, -⟩ := W.rimPartner_spec hp ht hz
  obtain ⟨u, huc, hu, hu0, hu1⟩ := exists_path hp ht hpole hy
  obtain ⟨v, hvc, hv, hv0, hv1⟩ := exists_path hp ht hpole hz
  have edge : ∀ {a : M}, a ∈ W.rim L → (toHalfPlane (invFun W.base (p a))).re = 0 ∧
      (toHalfPlane (invFun W.base (p a))).im = W.rimPlace a :=
    fun ha => toHalfPlane_of_circle (rim_coord ha) (hpole _ ha)
  obtain ⟨a, ha, b, hb, e⟩ := PlaneCurves.exists_eq_of_interleaved huc hvc
    (fun s hs' => (hu s hs').1)
    (fun s hs' => (hv s hs').1) (hu0 ▸ (edge hy).1) (hu1 ▸ (edge hyr).1) (hv0 ▸ (edge hz).1)
    (hv1 ▸ (edge hzr).1) (by rw [hu0, hv0, (edge hy).2, (edge hz).2]; exact h1)
    (by rw [hu1, hv0, (edge hyr).2, (edge hz).2]; exact h2)
    (by rw [hu1, hv1, (edge hyr).2, (edge hzr).2]; exact h3)
  obtain ⟨-, v₁, hv₁, hne₁, hb₁, e₁⟩ := hu a ha
  obtain ⟨-, v₂, hv₂, hne₂, hb₂, e₂⟩ := hv b hb
  have hbase := toHalfPlane_inj hne₁ hne₂ (e₁ ▸ e₂ ▸ e)
  have hv12 : v₁ = v₂ := hs (connectedComponentIn_subset _ _ hv₁)
    (connectedComponentIn_subset _ _ hv₂) (by rw [← hb₁, ← hb₂, hbase])
  subst hv12
  have hjoin : W.IsJoined L y z := by
    rw [IsJoined, connectedComponentIn_eq hv₁, ← connectedComponentIn_eq hv₂]
    exact mem_connectedComponentIn (W.rim_subset L hz)
  rcases ((W.rimPartner_spec hp ht hy).2.2 z hz).1 hjoin with rfl | rfl
  · exact lt_irrefl _ h1
  · exact lt_irrefl _ h2

/-- The map of places that takes each point of the rim to its partner. -/
private lemma exists_placeMap (hs : W.IsSimpleOverDisc L)
    (hpole : ∀ y ∈ W.rim L, invFun W.base (p y) ≠ (0, -1)) :
    ∃ f : W.rimPlace '' W.rim L →
      W.rimPlace '' W.rim L,
      ∀ y (hy : y ∈ W.rim L), (f ⟨_, mem_image_of_mem _ hy⟩ : ℝ) =
        W.rimPlace (W.rimPartner L y) := by
  choose g hg hgP using fun t : W.rimPlace '' W.rim L => t.2
  refine ⟨fun t => ⟨_, mem_image_of_mem _ (W.rimPartner_spec hp ht (hg t)).1⟩, fun y hy => ?_⟩
  exact congrArg (fun w => W.rimPlace (W.rimPartner L w))
    (injOn_rimPlace hs hpole (hg _) hy (hgP ⟨_, mem_image_of_mem _ hy⟩))

/-- **Blocks determine the pairing.** Two links without crossing over a disc with the same points
under their rims, none of whose pairs joins two points of one of three blocks, join these points
alike. -/
theorem isJoined_iff_of_blocks (ht' : W.IsTransverseToRim L') (hs : W.IsSimpleOverDisc L)
    (hs' : W.IsSimpleOverDisc L') (hpole : ∀ y ∈ W.rim L, invFun W.base (p y) ≠ (0, -1))
    (hrim : p '' W.rim L = p '' W.rim L') {blk : ℝ → Fin 3} (hm : Monotone blk)
    (hb : ∀ y ∈ W.rim L, ∀ z ∈ W.rim L, W.IsJoined L y z →
      blk (W.rimPlace y) = blk (W.rimPlace z) → z = y)
    (hb' : ∀ y ∈ W.rim L', ∀ z ∈ W.rim L', W.IsJoined L' y z →
      blk (W.rimPlace y) = blk (W.rimPlace z) → z = y)
    {y z y' z' : M} (hy : y ∈ W.rim L) (hz : z ∈ W.rim L) (hy' : y' ∈ W.rim L')
    (hz' : z' ∈ W.rim L') (ey : p y = p y') (ez : p z = p z') :
    W.IsJoined L y z ↔ W.IsJoined L' y' z' := by
  have hpole' : ∀ a ∈ W.rim L', invFun W.base (p a) ≠ (0, -1) := fun a ha => by
    obtain ⟨b, hb, e⟩ := hrim.symm.subset (mem_image_of_mem p ha)
    exact e ▸ hpole b hb
  have himg : W.rimPlace '' W.rim L = W.rimPlace '' W.rim L' := by
    rw [show W.rimPlace = (fun w => (invFun W.base w).1 / (1 + (invFun W.base w).2)) ∘ p from rfl,
      image_comp, image_comp, hrim]
  obtain ⟨f, hf⟩ := exists_placeMap hp ht hs hpole
  obtain ⟨g, hg⟩ := exists_placeMap hp ht' hs' hpole'
  let e : W.rimPlace '' W.rim L ≃ W.rimPlace '' W.rim L' := Equiv.setCongr himg
  have hfin : Finite (W.rimPlace '' W.rim L) := ((W.finite_rim hp ht).image W.rimPlace).to_subtype
  have : Fintype (W.rimPlace '' W.rim L) := Fintype.ofFinite _
  have hg' : ThreeBlocks.IsMatching (e.symm ∘ g ∘ e) := by
    have h := isMatching_rimPlace hp ht' hs' hpole' hg
    refine ⟨fun t => ?_, fun t => ?_, fun s t => h.noncrossing (e s) (e t)⟩
    · simp only [comp_apply, Equiv.apply_symm_apply, h.involutive (e t), Equiv.symm_apply_apply]
    · exact fun h' => h.ne (e t) (by simpa using congrArg e h')
  have hfg := ThreeBlocks.eq_of_noncrossing (blk := fun t : W.rimPlace '' W.rim L => blk t)
    (isMatching_rimPlace hp ht hs hpole hf) hg' (fun a b hab => hm hab)
    (by
      rintro ⟨_, a, ha, rfl⟩ h
      obtain ⟨hr, hne, hj⟩ := W.rimPartner_spec hp ht ha
      rw [hf a ha] at h
      exact hne (hb a ha _ hr ((hj _ hr).2 (Or.inr rfl)) h.symm))
    (by
      rintro ⟨_, a, ha, rfl⟩ h
      obtain ⟨a', ha', ea⟩ := himg.subset (mem_image_of_mem W.rimPlace ha)
      obtain ⟨hr, hne, hj⟩ := W.rimPartner_spec hp ht' ha'
      have : (e.symm (g (e ⟨_, mem_image_of_mem W.rimPlace ha⟩)) : ℝ) =
          W.rimPlace (W.rimPartner L' a') := by
        rw [show e ⟨_, mem_image_of_mem W.rimPlace ha⟩ = ⟨_, mem_image_of_mem W.rimPlace ha'⟩ from
          Subtype.ext ea.symm]
        exact hg a' ha'
      simp only [comp_apply, this] at h
      rw [show (W.rimPlace a : ℝ) = W.rimPlace a' from ea.symm] at h
      exact hne (hb' a' ha' _ hr ((hj _ hr).2 (Or.inr rfl)) h.symm))
  have hPy : W.rimPlace y = W.rimPlace y' := by simp only [rimPlace, ey]
  have hPz : W.rimPlace z = W.rimPlace z' := by simp only [rimPlace, ez]
  have hpart : W.rimPlace (W.rimPartner L y) = W.rimPlace (W.rimPartner L' y') := by
    have h := congrArg Subtype.val (congrFun hfg ⟨_, mem_image_of_mem W.rimPlace hy⟩)
    rw [hf y hy, comp_apply, comp_apply, show e ⟨_, mem_image_of_mem W.rimPlace hy⟩ =
      ⟨_, mem_image_of_mem W.rimPlace hy'⟩ from Subtype.ext hPy] at h
    exact h.trans (hg y' hy')
  have hi := injOn_rimPlace hs hpole
  have hi' := injOn_rimPlace hs' hpole'
  obtain ⟨hr, -, hj⟩ := W.rimPartner_spec hp ht hy
  obtain ⟨hr', -, hj'⟩ := W.rimPartner_spec hp ht' hy'
  rw [hj z hz, hj' z' hz', ← hi.eq_iff hz hy, ← hi.eq_iff hz hr, ← hi'.eq_iff hz' hy',
    ← hi'.eq_iff hz' hr']
  show W.rimPlace z = W.rimPlace y ∨ W.rimPlace z = _ ↔
    W.rimPlace z' = W.rimPlace y' ∨ W.rimPlace z' = _
  rw [hPz, hPy, hpart]

/-- A pair in a set without gaps on the edge gives a pair of neighbours there. -/
theorem exists_neighbour_pair (hs : W.IsSimpleOverDisc L)
    (hpole : ∀ y ∈ W.rim L, invFun W.base (p y) ≠ (0, -1)) {S : Set ℝ} [S.OrdConnected] {y z : M}
    (hy : y ∈ W.rim L) (hz : z ∈ W.rim L) (hyz : W.IsJoined L y z) (hne : z ≠ y)
    (hyS : W.rimPlace y ∈ S) (hzS : W.rimPlace z ∈ S) :
    ∃ a ∈ W.rim L, ∃ b ∈ W.rim L, W.IsJoined L a b ∧
      W.rimPlace a ∈ S ∧ W.rimPlace b ∈ S ∧
      W.rimPlace a < W.rimPlace b ∧
      ∀ c ∈ W.rim L, W.rimPlace c ∉
        Ioo (W.rimPlace a) (W.rimPlace b) := by
  obtain ⟨f, hf⟩ := exists_placeMap hp ht hs hpole
  have : Finite (W.rimPlace '' W.rim L) := ((W.finite_rim hp ht).image W.rimPlace).to_subtype
  have : (Subtype.val ⁻¹' S : Set (W.rimPlace '' W.rim L)).OrdConnected :=
    ⟨fun a ha b hb c hc => Set.OrdConnected.out ‹S.OrdConnected› ha hb ⟨hc.1, hc.2⟩⟩
  obtain ⟨hr, -, hj⟩ := W.rimPartner_spec hp ht hy
  obtain rfl : z = W.rimPartner L y := ((hj z hz).1 hyz).resolve_left hne
  obtain ⟨⟨_, a, ha, rfl⟩, haS, hbS, hab, hnext⟩ := ThreeBlocks.exists_neighbour
    (isMatching_rimPlace hp ht hs hpole hf) (S := Subtype.val ⁻¹' S)
    (x := ⟨_, mem_image_of_mem W.rimPlace hy⟩) hyS (by rw [mem_preimage, hf y hy]; exact hzS)
  obtain ⟨hra, -, hja⟩ := W.rimPartner_spec hp ht ha
  rw [mem_preimage, hf a ha] at hbS
  rw [← Subtype.coe_lt_coe, hf a ha] at hab
  refine ⟨a, ha, _, hra, (hja _ hra).2 (Or.inr rfl), haS, hbS, hab, fun c hc hmem => ?_⟩
  have := hnext ⟨_, mem_image_of_mem W.rimPlace hc⟩ hmem.1
  rw [← Subtype.coe_le_coe, hf a ha] at this
  exact (not_lt.2 this) hmem.2

omit hp ht [T2Space F] [T2Space M] in
/-- What lies under the rim is what the shadow has on the circle. -/
theorem image_rim_eq_inter :
    p '' W.rim L = p '' L.image ∩ W.base '' {z | z.1 ^ 2 + z.2 ^ 2 = 1} := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨mem_image_of_mem p hy.1, _, rim_coord hy, base_coord hy⟩
  · rintro ⟨⟨y, hy, rfl⟩, z, hz, e⟩
    obtain ⟨q, rfl, hq⟩ := W.exists_space_eq (y := y) (e ▸ mem_range_self z)
    refine ⟨_, ⟨hy, q, ?_, rfl⟩, rfl⟩
    obtain rfl : z = planeProj q := W.isSurfaceWindow.2.1 (e.trans hq.symm)
    simpa [axisDistSq, planeProj] using hz

omit ht in
/-- Without crossing over the disc two points are joined when their points of the surface lie in
one component of the shadow in the disc. -/
theorem isJoined_iff_mem_connectedComponentIn (hs : W.IsSimpleOverDisc L) {y z : M}
    (hy : y ∈ L.image ∩ W.tube 1) (hz : z ∈ L.image ∩ W.tube 1) :
    W.IsJoined L y z ↔
      p z ∈ connectedComponentIn (p '' L.image ∩ W.closedDisc 1) (p y) := by
  have himg : p '' (L.image ∩ W.tube 1) = p '' L.image ∩ W.closedDisc 1 := by
    rw [tube_eq_preimage, image_inter_preimage]
  refine ⟨fun h => ?_, fun h => isJoined_of_isPreconnected hp hs hy hz
    isPreconnected_connectedComponentIn (himg ▸ connectedComponentIn_subset _ _)
    (mem_connectedComponentIn (himg.subset (mem_image_of_mem p hy))) h⟩
  exact (isPreconnected_connectedComponentIn.image p hp.continuousOn).subset_connectedComponentIn
    (mem_image_of_mem p (mem_connectedComponentIn hy))
    ((image_mono (connectedComponentIn_subset _ _)).trans himg.subset) (mem_image_of_mem p h)

/-- **An exchange at one pair.** If all points that a link loses over the disc lie on the component
of one pair of its rim, and another link with the same points under the rim still joins this pair,
the two links join the points of the rim alike. -/
theorem isJoined_iff_of_exchange (ht' : W.IsTransverseToRim L') (hs : W.IsSimpleOverDisc L)
    (hs' : W.IsSimpleOverDisc L') (hrim : p '' W.rim L = p '' W.rim L') {B : Set F} {y z : M}
    (hy : y ∈ W.rim L) (hz : z ∈ W.rim L) (hne : z ≠ y) (hyz : W.IsJoined L y z)
    (hB : p '' L.image ∩ W.closedDisc 1 ∩ B ⊆
      connectedComponentIn (p '' L.image ∩ W.closedDisc 1) (p y))
    (hsub : (p '' L.image ∩ W.closedDisc 1) \ B ⊆ p '' L'.image)
    (hjoin : p z ∈ connectedComponentIn (p '' L'.image ∩ W.closedDisc 1) (p y))
    {u v u' v' : M} (hu : u ∈ W.rim L) (hv : v ∈ W.rim L) (hu' : u' ∈ W.rim L')
    (hv' : v' ∈ W.rim L') (eu : p u = p u') (ev : p v = p v') :
    W.IsJoined L u v ↔ W.IsJoined L' u' v' := by
  set Y := p '' L.image ∩ W.closedDisc 1
  set Y' := p '' L'.image ∩ W.closedDisc 1
  have key : ∀ {a}, a ∈ W.rim L → ∀ b ∈ W.rim L, W.IsJoined L a b →
      p b ∈ connectedComponentIn Y' (p a) := by
    intro a ha b hb hab
    obtain ⟨a', ha', ea⟩ := hrim.subset (mem_image_of_mem p ha)
    have haY' : p a ∈ Y' := ⟨⟨a', ha'.1, ea⟩,
      (W.tube_eq_preimage 1).subset (W.rim_subset L ha).2⟩
    have hab' := (isJoined_iff_mem_connectedComponentIn hp hs (W.rim_subset L ha)
      (W.rim_subset L hb)).1 hab
    by_cases h0 : p a ∈ connectedComponentIn Y (p y)
    · have hya := (isJoined_iff_mem_connectedComponentIn hp hs (W.rim_subset L hy)
        (W.rim_subset L ha)).2 h0
      have hyb : W.IsJoined L y b := by
        rw [IsJoined, connectedComponentIn_eq hya]; exact hab
      obtain ⟨-, -, hj⟩ := W.rimPartner_spec hp ht hy
      obtain rfl : z = W.rimPartner L y := ((hj z hz).1 hyz).resolve_left hne
      rcases (hj a ha).1 hya with rfl | rfl <;> rcases (hj b hb).1 hyb with rfl | rfl
      · exact mem_connectedComponentIn haY'
      · exact hjoin
      · rw [← connectedComponentIn_eq hjoin]
        exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, hjoin⟩)
      · exact mem_connectedComponentIn haY'
    · refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, hab'⟩)) ?_ hab'
      intro w hw
      have hwY := connectedComponentIn_subset _ _ hw
      refine ⟨hsub ⟨hwY, fun hwB => h0 ?_⟩, hwY.2⟩
      rw [connectedComponentIn_eq (hB ⟨hwY, hwB⟩), ← connectedComponentIn_eq hw]
      exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, hab'⟩)
  have hjoined' : ∀ {a b a' b'}, a ∈ W.rim L → b ∈ W.rim L → a' ∈ W.rim L' → b' ∈ W.rim L' →
      p a = p a' → p b = p b' → W.IsJoined L a b → W.IsJoined L' a' b' :=
    fun {a b _ _} ha hb ha' hb' ea eb h =>
      (isJoined_iff_mem_connectedComponentIn hp hs' (W.rim_subset L' ha') (W.rim_subset L' hb')).2
        (ea ▸ eb ▸ key ha b hb h)
  refine ⟨hjoined' hu hv hu' hv' eu ev, fun h => ?_⟩
  obtain ⟨hr, hru, hj⟩ := W.rimPartner_spec hp ht hu
  obtain ⟨w, hw, ew⟩ := hrim.subset (mem_image_of_mem p hr)
  have hjw := hjoined' hu hr hu' hw eu ew.symm ((hj _ hr).2 (Or.inr rfl))
  obtain ⟨-, -, hj'⟩ := W.rimPartner_spec hp ht' hu'
  have hinj : ∀ {a b}, a ∈ W.rim L → b ∈ W.rim L → p a = p b → a = b := fun ha hb e =>
    hs (W.rim_subset L ha) (W.rim_subset L hb) e
  have hwu : w ≠ u' := fun e => hru (hinj hr hu (by rw [← ew, e, ← eu]))
  obtain rfl : w = W.rimPartner L' u' := ((hj' w hw).1 hjw).resolve_left hwu
  refine (hj v hv).2 ?_
  rcases (hj' v' hv').1 h with e | e
  · exact Or.inl (hinj hv hu (by rw [ev, e, ← eu]))
  · exact Or.inr (hinj hv hr (by rw [ev, e, ew]))

end FibreWindow

end Canon
