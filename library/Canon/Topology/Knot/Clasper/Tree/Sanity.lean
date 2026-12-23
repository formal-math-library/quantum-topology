import Canon.Topology.Knot.Clasper.Tree
import Canon.Models.EmptyClasperSurgery
import Canon.Models.PlaneClasper
import Canon.Lemmas.Topology.Knot.Clasper.TreeExamples
import Canon.Lemmas.Topology.Knot.Clasper.TetrahedralClasper
import Canon.Clasper.TreeClasper.Sanity
import Canon.Models.TwoCircleHopf
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Tests for the tree and forest claspers of `Canon.Topology.Knot.Clasper.Tree`

Claspers in `ℂ × ℝ` on which the notions are decided:

* the I-shaped claspers (two leaves, or two disk-leaves, joined by one band) and the hoop, whose two
  disk-leaves each meet a circle once: trees; admissible and strict exactly with disk-leaves; simple
  exactly when the disk-leaves meet the link once;
* the I-shaped clasper with one disk-leaf and one leaf: an admissible tree that is not strict;
* two copies of the I-shaped clasper at different heights: a strict forest with two components,
  not a tree;
* the I-shaped clasper with two hoops through each of its disk-leaves: a strict tree that is not
  simple, although every disk-leaf meets the link;
* the Y-shaped clasper (one node, three disk-leaves): a strict tree of degree `2`; with a link
  through the three disk-leaves it is simple; two copies of it: a simple forest, not a tree;
* the tetrahedral clasper with four boxes: no component of it is a tree component;
* the clasper without constituents: a forest with no component, not a tree.

The last sections hold what the definitions give for every clasper: a tree clasper is one component
without boxes whose nodes and edges form a simply connected set, and the strict and simple ones add
the conditions on leaves and disk-leaves. They agree with the tree claspers `Clasper.TreeClasper`
for a subset of an oriented manifold: claspers with the same constituents are tree claspers in both
senses, and strict and simple in both. The edge between two disk-leaves is such a pair.
-/

noncomputable section

namespace Clasper.DiskBandExample

open Set unitInterval PlaneClasper
open scoped Manifold ContDiff

theorem simplyConnectedSpace_range_bandFun : SimplyConnectedSpace (range bandFun) := by
  have : ContractibleSpace I :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, left_mem_Icc.2 zero_le_one⟩
  have : ContractibleSpace (range bandFun) :=
    (PlaneClasper.band.isEmbedding.toHomeomorph).symm.contractibleSpace
  infer_instance

variable {κ : ConstituentKind} (hκ : κ = .leaf ∨ κ = .diskLeaf)

theorem surface_eq : (iClasper κ hκ).surface =
    range (PlaneClasper.piece κ 0) ∪ range bandFun ∪ range (PlaneClasper.piece κ 1) := by
  show (⋃ c : Fin 2, range (PlaneClasper.piece κ c)) ∪ (⋃ _e : Unit, range bandFun) = _
  ext x
  simp only [mem_union, mem_iUnion, Fin.exists_fin_two, exists_const]
  tauto

theorem isConnected_surface : IsConnected (iClasper κ hκ).surface := by
  have : ConnectedSpace κ.model :=
    isConnected_iff_connectedSpace.1 (ConstituentKind.isConnected_model κ)
  have : ConnectedSpace I := isConnected_iff_connectedSpace.1 (isConnected_Icc zero_le_one)
  have hA : ∀ c, IsConnected (range (PlaneClasper.piece κ c)) := fun c =>
    isConnected_range (PlaneClasper.piece κ c).2
  have hB : IsConnected (range bandFun) := isConnected_range continuous_bandFun
  obtain ⟨z₀, -, h₀⟩ := (iClasper κ hκ).end_mem () false 0
  obtain ⟨z₁, -, h₁⟩ := (iClasper κ hκ).end_mem () true 0
  rw [surface_eq]
  have h01 : (range (PlaneClasper.piece κ 0) ∩ range bandFun).Nonempty :=
    ⟨bandFun (0, 0), ⟨z₀, h₀⟩, mem_range_self _⟩
  have h12 : ((range (PlaneClasper.piece κ 0) ∪ range bandFun) ∩
      range (PlaneClasper.piece κ 1)).Nonempty :=
    ⟨bandFun (1, 0), Or.inr (mem_range_self _), ⟨z₁, h₁⟩⟩
  exact IsConnected.union h12 (IsConnected.union h01 (hA 0) hB) (hA 1)

theorem carrier_eq (K : (iClasper κ hκ).Component) : K.carrier = (iClasper κ hκ).surface := by
  obtain ⟨x, hx, hK⟩ := K.exists_eq
  rw [hK, (isConnected_surface hκ).isPreconnected.connectedComponentIn hx]

def component : (iClasper κ hκ).Component :=
  ⟨connectedComponentIn (iClasper κ hκ).surface (bandFun (0, 0)),
    bandFun (0, 0), by rw [surface_eq]; exact Or.inl (Or.inr (mem_range_self _)), rfl⟩

theorem mem_constituents (K : (iClasper κ hκ).Component) (c : Fin 2) : c ∈ K.constituents := by
  change range (PlaneClasper.piece κ c) ⊆ K.carrier
  rw [carrier_eq hκ K, surface_eq]
  fin_cases c
  · exact subset_union_left.trans subset_union_left
  · exact subset_union_right

theorem nodeEdge_eq (K : (iClasper κ hκ).Component) :
    K.carrier ∩ ((iClasper κ hκ).kindSet .node ∪ (iClasper κ hκ).edgeSet) = range bandFun := by
  have hn : (iClasper κ hκ).kindSet .node = ∅ := by
    refine iUnion_eq_empty.2 fun c => iUnion_eq_empty.2 fun h => absurd h ?_
    rcases hκ with rfl | rfl
    · exact (by decide : ConstituentKind.leaf ≠ .node)
    · exact (by decide : ConstituentKind.diskLeaf ≠ .node)
  have he : (iClasper κ hκ).edgeSet = range bandFun :=
    show (⋃ _e : Unit, range bandFun) = range bandFun from iUnion_const _
  rw [hn, he, empty_union, carrier_eq hκ K, surface_eq]
  exact inter_eq_right.2 (subset_union_left.trans' subset_union_right)

theorem component_isTree (K : (iClasper κ hκ).Component) : K.IsTree := by
  refine ⟨fun c _ => ?_, ?_⟩
  · rcases hκ with rfl | rfl
    · exact (by decide : ConstituentKind.leaf ≠ .box)
    · exact (by decide : ConstituentKind.diskLeaf ≠ .box)
  · rw [nodeEdge_eq hκ K]
    exact simplyConnectedSpace_range_bandFun

theorem isTree : (iClasper κ hκ).IsTree := ⟨isConnected_surface hκ, component_isTree hκ⟩

theorem isForest : (∀ K : (iClasper κ hκ).Component, K.IsTree) := component_isTree hκ

theorem diskClasper_isAdmissibleForest : (∀ K : diskClasper.Component, K.IsAdmissible) := fun K =>
  ⟨component_isTree _ K, (0 : Fin 2), mem_constituents (.inr rfl) K 0, rfl⟩

theorem diskClasper_isStrictTree : diskClasper.IsStrictTree :=
  ⟨isConnected_surface _, fun K => ⟨diskClasper_isAdmissibleForest K,
    fun _ _ => (by decide : ConstituentKind.diskLeaf ≠ .leaf)⟩⟩

theorem diskClasper_isStrictForest : (∀ K : diskClasper.Component, K.IsStrict) :=
  diskClasper_isStrictTree.2

theorem leafClasper_isTree_and_not_isAdmissibleForest :
    leafClasper.IsTree ∧ ¬ (∀ K : leafClasper.Component, K.IsAdmissible) := by
  refine ⟨isTree _, fun h => ?_⟩
  obtain ⟨c, -, hc⟩ := (h (component (.inl rfl))).2
  exact (by decide : ConstituentKind.leaf ≠ .diskLeaf) hc

theorem diskClasper_not_isSimpleTree : ¬ diskClasper.IsSimpleTree := by
  intro h
  obtain ⟨-, p, hp⟩ :=
    (h.2 (component (.inr rfl))).2 (0 : Fin 2) (mem_constituents (.inr rfl) _ 0) rfl
  obtain ⟨x, -⟩ := (hp.symm.subset (mem_singleton p)).2
  exact isEmptyElim x

theorem diskClasper_not_isSimpleForest : ¬ (∀ K : diskClasper.Component, K.IsSimple) := fun h =>
  diskClasper_not_isSimpleTree ⟨isConnected_surface _, h⟩

/-- The I-shaped clasper with two disk-leaves is a strict tree clasper that is not simple: its
disk-leaves miss the empty link. -/
theorem diskClasper_isStrictTree_and_not_isSimpleTree :
    diskClasper.IsStrictTree ∧ ¬ diskClasper.IsSimpleTree :=
  ⟨diskClasper_isStrictTree, diskClasper_not_isSimpleTree⟩

/-- It is a strict forest clasper that is not simple. -/
theorem diskClasper_isStrictForest_and_not_isSimpleForest :
    (∀ K : diskClasper.Component, K.IsStrict) ∧ ¬ (∀ K : diskClasper.Component, K.IsSimple) :=
  ⟨diskClasper_isStrictForest, diskClasper_not_isSimpleForest⟩

theorem diskClasper_degree : diskClasper.degree = 1 := by
  have : IsEmpty {c // diskClasper.kind c = .node} :=
    ⟨fun c => (by decide : ConstituentKind.diskLeaf ≠ .node) c.2⟩
  simp [Clasper.degree]

theorem diskClasper_component_degree (K : diskClasper.Component) : K.degree = 1 := by
  have : IsEmpty {c // c ∈ K.constituents ∧ diskClasper.kind c = .node} :=
    ⟨fun c => (by decide : ConstituentKind.diskLeaf ≠ .node) c.2.2⟩
  simp [Clasper.Component.degree]

theorem diskClasper_iInf_degree : (⨅ K : diskClasper.Component, (K.degree : ℕ∞)) = 1 := by
  have : Nonempty diskClasper.Component := ⟨component (.inr rfl)⟩
  simp only [diskClasper_component_degree, Nat.cast_one]
  exact iInf_const

theorem tetrahedral_degree : (TetrahedralClasper.clasper .node rfl).degree = 5 := by
  show Nat.card {c : Fin 4 // ConstituentKind.node = .node} + 1 = 5
  rw [Nat.card_eq_fintype_card]
  decide


/-- A thickening of the disc `(a + z, 0)` whose fibre over the centre runs along a set `R`: the
disc is pushed along a curve in `R` that is parametrised by its height. -/
theorem exists_fibre_thickening (S : Set ℂ) (a : ℂ) (φ : C(I, ℂ)) {R : Set (ℂ × ℝ)}
    (hφ : φ ⟨1 / 2, by norm_num, by norm_num⟩ = 0)
    (hR : ∀ s : I, (a + φ s, (s : ℝ) - 1 / 2) ∈ R) {z : S} (hz : (z : ℂ) = 0) :
    ∃ T : C(S × I, ℂ × ℝ), Function.Injective T ∧
      (∀ w : S, T (w, ⟨1 / 2, by norm_num, by norm_num⟩) = (a + (w : ℂ), 0)) ∧
      ∀ s, T (z, s) ∈ R :=
  ⟨⟨fun q => (a + (q.1 : ℂ) + φ q.2, (q.2 : ℝ) - 1 / 2), by fun_prop⟩, by
    rintro ⟨w, s⟩ ⟨w', s'⟩ h
    simp only [ContinuousMap.coe_mk, Prod.mk.injEq] at h
    obtain rfl : s = s' := Subtype.ext (by linarith [h.2])
    exact Prod.ext (Subtype.ext (add_left_cancel (add_right_cancel h.1))) rfl,
    fun w => by
      simp only [ContinuousMap.coe_mk, hφ, add_zero]
      exact Prod.ext rfl (by norm_num),
    fun s => by
      simp only [ContinuousMap.coe_mk, hz, add_zero]
      exact hR s⟩

def hoopFun (ζ : Circle) : ℂ × ℝ := (((2 * (ζ : ℂ).re : ℝ) : ℂ), 2 * (ζ : ℂ).im)

def hoopThick (x : Circle × I × I) : ℂ × ℝ :=
  ((((2 + ((x.2.2 : ℝ) - 1 / 2) / 5) * (x.1 : ℂ).re : ℝ) : ℂ) +
      ((((x.2.1 : ℝ) - 1 / 2) / 5 : ℝ) : ℂ) * Complex.I,
    (2 + ((x.2.2 : ℝ) - 1 / 2) / 5) * (x.1 : ℂ).im)

theorem continuous_hoopThick : Continuous hoopThick := by unfold hoopThick; fun_prop

theorem hoopThick_injective : Function.Injective hoopThick := by
  rintro ⟨ζ, s, u⟩ ⟨ζ', s', u'⟩ hq
  simp only [hoopThick, Prod.mk.injEq] at hq
  obtain ⟨hw, hz⟩ := hq
  have hre := congrArg Complex.re hw
  have him := congrArg Complex.im hw
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_re, Complex.I_im, mul_zero,
    mul_one, add_zero, zero_add] at hre him
  have hu1 := u.2.1; have hu2 := u.2.2; have hu1' := u'.2.1; have hu2' := u'.2.2
  set r : ℝ := 2 + ((u : ℝ) - 1 / 2) / 5 with hrd
  set r' : ℝ := 2 + ((u' : ℝ) - 1 / 2) / 5 with hrd'
  have hre' : r * (ζ : ℂ).re = r' * (ζ' : ℂ).re := by linarith
  have e : (r - r') * (r + r') = 0 := by
    linear_combination (r * (ζ : ℂ).re + r' * (ζ' : ℂ).re) * hre' +
      (r * (ζ : ℂ).im + r' * (ζ' : ℂ).im) * hz - r ^ 2 * circle_re_sq_add_im_sq ζ +
      r' ^ 2 * circle_re_sq_add_im_sq ζ'
  have hrr : r = r' := by
    rcases mul_eq_zero.1 e with h | h
    · linarith
    · linarith
  have hr0 : r ≠ 0 := by linarith
  rw [← hrr] at hre' hz
  refine Prod.ext (Circle.coe_inj.1 (Complex.ext (mul_left_cancel₀ hr0 hre')
    (mul_left_cancel₀ hr0 hz))) (Prod.ext (Subtype.ext (by linarith)) (Subtype.ext ?_))
  linarith

theorem hoopThick_half (ζ : Circle) :
    hoopThick (ζ, ⟨1 / 2, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩) =
      hoopFun ζ := by
  refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [hoopThick, hoopFun]

def hoopLink : PlaneClasper.circPattern.Link where
  toFun := ⟨fun x => hoopFun (PlaneClasper.proj x), by unfold hoopFun; fun_prop⟩
  toFun_boundaryPoint e := e.1.elim
  mem_interior _ _ := by rw [ModelWithCorners.interior_eq_univ]; trivial
  tame := ⟨⟨fun q => hoopThick (PlaneClasper.proj q.1, q.2), continuous_hoopThick.comp
      (by fun_prop)⟩,
    fun q q' hq => by
      have h' := hoopThick_injective hq
      simp only [Prod.mk.injEq] at h'
      exact Prod.ext (PlaneClasper.proj_injective h'.1) h'.2,
    fun x => hoopThick_half (PlaneClasper.proj x), fun e => e.1.elim⟩

theorem bandY_sq_le (t : I) : bandY t ^ 2 ≤ 1 / 16 := by
  have h1 := t.2.1; have h2 := t.2.2
  unfold bandY
  nlinarith

theorem bandFun_ne_hoopFun (p : I × I) (ζ : Circle) : bandFun p ≠ hoopFun ζ := by
  intro h
  have h2 := congrArg Prod.snd h
  have h1 := congrArg (fun q : ℂ × ℝ => q.1.re) h
  simp only [bandFun, hoopFun] at h2
  simp only [bandFun_re, hoopFun, Complex.ofReal_re] at h1
  have hc := circle_re_sq_add_im_sq ζ
  have him : (ζ : ℂ).im = 0 := by linarith
  rw [him] at hc
  have ha0 : 0 < bandA p.2 := Real.sqrt_pos.2 (by nlinarith [bandY_sq_le p.2])
  have ha1 := bandA_le_one p.2
  have hs0 := p.1.2.1
  have hs1 := p.1.2.2
  have hX : ((bandA p.2 - 2) * (1 - 2 * (p.1 : ℝ))) ^ 2 = 4 := by rw [h1]; nlinarith
  have hS : (1 - 2 * (p.1 : ℝ)) ^ 2 ≤ 1 := by nlinarith
  have hA : (bandA p.2 - 2) ^ 2 < 4 := by nlinarith
  rw [mul_pow] at hX
  nlinarith [mul_le_mul_of_nonneg_left hS (sq_nonneg (bandA p.2 - 2))]

theorem eq_zero_of_piece_eq_hoopFun (c : Fin 2) (z : ConstituentKind.diskLeaf.model)
    (ζ : Circle) (h : PlaneClasper.piece .diskLeaf c z = hoopFun ζ) : (z : ℂ) = 0 := by
  have hz := PlaneClasper.norm_le_one_of_mem (.inr rfl) z
  have h1 : BasicClasper.center c + (z : ℂ) = ((2 * (ζ : ℂ).re : ℝ) : ℂ) := congrArg Prod.fst h
  have h2 : (0 : ℝ) = 2 * (ζ : ℂ).im := congrArg Prod.snd h
  have hc := circle_re_sq_add_im_sq ζ
  have him0 : (ζ : ℂ).im = 0 := by linarith
  rw [him0] at hc
  have hre := congrArg Complex.re h1
  have him := congrArg Complex.im h1
  have hn := norm_sq_eq_re_sq_add_im_sq (z : ℂ)
  have hab := Complex.abs_re_le_norm (z : ℂ)
  have c0 : BasicClasper.center 0 = -2 := rfl
  have c1 : BasicClasper.center 1 = 2 := rfl
  have hr : ((ζ : ℂ).re - 1) * ((ζ : ℂ).re + 1) = 0 := by nlinarith
  fin_cases c
  · simp only [Fin.zero_eta, c0, Complex.add_re, Complex.neg_re, Complex.re_ofNat,
      Complex.ofReal_re, Complex.add_im, Complex.neg_im, Complex.im_ofNat, neg_zero, zero_add,
      Complex.ofReal_im] at hre him
    rcases mul_eq_zero.1 hr with h3 | h3
    · have : (z : ℂ).re = 4 := by linarith
      rw [this] at hab
      norm_num at hab
      linarith
    · exact Complex.ext (by simp only [Complex.zero_re]; linarith) (by simpa using him)
  · simp only [Fin.mk_one, c1, Complex.add_re, Complex.re_ofNat, Complex.ofReal_re,
      Complex.add_im, Complex.im_ofNat, zero_add, Complex.ofReal_im] at hre him
    rcases mul_eq_zero.1 hr with h3 | h3
    · exact Complex.ext (by simp only [Complex.zero_re]; linarith) (by simpa using him)
    · have : (z : ℂ).re = -4 := by linarith
      rw [this] at hab
      norm_num at hab
      linarith

/-- The hoop near the centre of the disc `c`, parametrised by its height. -/
def hoopShift (c : Fin 2) : C(I, ℂ) :=
  ⟨fun s => ((if c = 0 then (-1 : ℝ) else 1) *
    (Real.sqrt (4 - ((s : ℝ) - 1 / 2) ^ 2) - 2) : ℝ), by fun_prop⟩

theorem hoopShift_half (c : Fin 2) : hoopShift c ⟨1 / 2, by norm_num, by norm_num⟩ = 0 := by
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  simp [hoopShift, h4]

theorem hoopShift_mem (c : Fin 2) (s : I) :
    (BasicClasper.center c + hoopShift c s, (s : ℝ) - 1 / 2) ∈ range hoopLink.toFun := by
  set h : ℝ := (s : ℝ) - 1 / 2 with hh
  set sg : ℝ := if c = 0 then -1 else 1 with hsg
  have hb : h ^ 2 ≤ 4 := by nlinarith [s.2.1, s.2.2]
  have hs : Real.sqrt (4 - h ^ 2) ^ 2 = 4 - h ^ 2 := Real.sq_sqrt (by linarith)
  have hsg2 : sg ^ 2 = 1 := by rw [hsg]; split_ifs <;> norm_num
  have hm : ((sg * Real.sqrt (4 - h ^ 2) / 2 : ℝ) : ℂ) + ((h / 2 : ℝ) : ℂ) * Complex.I ∈
      Metric.sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
      norm_sq_eq_re_sq_add_im_sq]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_re, Complex.I_im, mul_zero,
      mul_one, add_zero, zero_add]
    rw [div_pow, div_pow, mul_pow, hsg2, hs]
    ring
  refine ⟨Sum.inl ⟨(), ⟨_, hm⟩⟩, ?_⟩
  show hoopFun ⟨_, hm⟩ = (_, h)
  rw [show hoopShift c s = ((sg * (Real.sqrt (4 - h ^ 2) - 2) : ℝ) : ℂ) from rfl]
  clear_value h
  fin_cases c <;> refine Prod.ext (Complex.ext ?_ ?_) ?_ <;>
    simp [hoopFun, BasicClasper.center, sg] <;> ring

def hoopClasper : Clasper hoopLink where
  Constituent := Fin 2
  kind _ := .diskLeaf
  Edge := Unit
  target := PlaneClasper.target
  piece := PlaneClasper.piece .diskLeaf
  piece_tame := diskClasper.piece_tame
  band _ := PlaneClasper.band
  piece_injective := diskClasper.piece_injective
  band_injective := diskClasper.band_injective
  end_mem := diskClasper.end_mem
  band_meets := diskClasper.band_meets
  mem_interior := diskClasper.mem_interior
  disjoint_link := ⟨fun _ _ _ h => absurd rfl h, fun _ p x => bandFun_ne_hoopFun p _⟩
  diskLeaf_meets c _ := by
    refine ⟨(finite_singleton (⟨0, Metric.mem_closedBall_self zero_le_one⟩ :
      ConstituentKind.diskLeaf.model)).subset ?_, ?_⟩
    · rintro z ⟨x, hx⟩
      exact Subtype.ext (eq_zero_of_piece_eq_hoopFun c z (PlaneClasper.proj x) hx)
    · intro z x hx
      have hz := eq_zero_of_piece_eq_hoopFun c z (PlaneClasper.proj x) hx
      refine ⟨by rw [hz, norm_zero]; norm_num, exists_fibre_thickening _ (BasicClasper.center c)
        (hoopShift c) (hoopShift_half c) (hoopShift_mem c) hz⟩
  card_ends := diskClasper.card_ends
  output := diskClasper.output
  target_output := diskClasper.target_output

theorem hoopClasper_inter_eq (c : Fin 2) :
    range (hoopClasper.piece c) ∩ range hoopLink.toFun = {(BasicClasper.center c, 0)} := by
  ext q
  simp only [mem_inter_iff, mem_range, mem_singleton_iff]
  constructor
  · rintro ⟨⟨z, rfl⟩, ⟨x, hx⟩⟩
    have h0 := eq_zero_of_piece_eq_hoopFun c z (PlaneClasper.proj x) hx.symm
    show (BasicClasper.center c + (z : ℂ), (0 : ℝ)) = _
    rw [h0, add_zero]
  · rintro rfl
    refine ⟨⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩, ?_⟩, ?_⟩
    · show (BasicClasper.center c + ((0 : ℂ)), (0 : ℝ)) = _
      rw [add_zero]
    · fin_cases c
      · refine ⟨Sum.inl ⟨(), Circle.exp Real.pi⟩, ?_⟩
        show hoopFun (Circle.exp Real.pi) = _
        refine Prod.ext (Complex.ext ?_ ?_) ?_ <;>
          simp [hoopFun, Circle.coe_exp, Complex.exp_pi_mul_I, BasicClasper.center]
      · refine ⟨Sum.inl ⟨(), 1⟩, ?_⟩
        show hoopFun 1 = _
        refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [hoopFun, BasicClasper.center]

theorem hoopClasper_isSimpleDiskLeaf (c : Fin 2) : hoopClasper.IsSimpleDiskLeaf c :=
  ⟨rfl, _, hoopClasper_inter_eq c⟩

theorem hoopClasper_component_isTree (K : hoopClasper.Component) : K.IsTree :=
  component_isTree (κ := .diskLeaf) (.inr rfl) ⟨K.carrier, K.exists_eq⟩

theorem hoopClasper_isConnected : IsConnected hoopClasper.surface :=
  isConnected_surface (κ := .diskLeaf) (.inr rfl)

theorem hoopClasper_isSimpleTree : hoopClasper.IsSimpleTree :=
  ⟨hoopClasper_isConnected, fun K =>
    ⟨⟨⟨hoopClasper_component_isTree K, (0 : Fin 2),
      mem_constituents (κ := .diskLeaf) (.inr rfl) ⟨K.carrier, K.exists_eq⟩ 0, rfl⟩,
      fun _ _ => (by decide : ConstituentKind.diskLeaf ≠ .leaf)⟩,
      fun c _ _ => hoopClasper_isSimpleDiskLeaf c⟩⟩

theorem hoopClasper_isSimpleForest : (∀ K : hoopClasper.Component, K.IsSimple) := hoopClasper_isSimpleTree.2

theorem hoopClasper_meets :
    range (hoopClasper.piece (0 : Fin 2)) ∩ range hoopLink.toFun = {((-2 : ℂ), (0 : ℝ))} ∧
      range (hoopClasper.piece (1 : Fin 2)) ∩ range hoopLink.toFun = {((2 : ℂ), (0 : ℝ))} :=
  ⟨hoopClasper_inter_eq 0, hoopClasper_inter_eq 1⟩

/-- Two concentric hoops, of radius `2` and `12 / 5`. -/
def hoopScale (b : Bool) : ℝ := if b then 6 / 5 else 1

/-- The two hoops, as a link with two circles. -/
def doubleHoopFun (p : Bool × Circle) : ℂ × ℝ := hoopScale p.1 • hoopFun p.2

/-- A thickening of the two hoops. -/
def doubleHoopThick (q : (Bool × Circle) × I × I) : ℂ × ℝ :=
  hoopScale q.1.1 • hoopThick (q.1.2, q.2)

/-- The link pattern of two circles. -/
def doublePattern : LinkPattern 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) where
  circles := Bool
  arcs := Empty
  endpoint e := e.1.elim
  endpoint_injective e := e.1.elim
  endpoint_mem e := e.1.elim

/-- The projection of its source onto the two circles. -/
def doubleProj : C(doublePattern.Source, Bool × Circle) :=
  ⟨Sum.elim (fun x => (x.1, x.2)) (fun x => x.1.elim),
    continuous_sum_dom.2 ⟨continuous_sigma fun _ => continuous_const.prodMk continuous_id,
      continuous_sigma fun a => a.elim⟩⟩

theorem doubleProj_injective : Function.Injective doubleProj := by
  rintro (⟨b, ζ⟩ | ⟨a, _⟩) (⟨b', ζ'⟩ | ⟨a', _⟩) h
  · simp only [doubleProj, ContinuousMap.coe_mk, Sum.elim_inl] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  · exact a'.elim
  · exact a.elim
  · exact a.elim

theorem continuous_hoopScale : Continuous hoopScale := continuous_of_discreteTopology

theorem hoopScale_pos (b : Bool) : 0 < hoopScale b := by cases b <;> norm_num [hoopScale]

theorem doubleHoopThick_injective : Function.Injective doubleHoopThick := by
  have hr : ∀ (b : Bool) (ζ : Circle) (v u : I),
      (hoopScale b • hoopThick (ζ, v, u)).1.re ^ 2 + (hoopScale b • hoopThick (ζ, v, u)).2 ^ 2 =
        hoopScale b ^ 2 * (2 + ((u : ℝ) - 1 / 2) / 5) ^ 2 := fun b ζ v u => by
    simp only [hoopThick, Prod.smul_fst, Prod.smul_snd, Complex.smul_re, smul_eq_mul,
      Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]
    linear_combination (hoopScale b ^ 2 * (2 + ((u : ℝ) - 1 / 2) / 5) ^ 2) *
      circle_re_sq_add_im_sq ζ
  rintro ⟨⟨b, ζ⟩, v, u⟩ ⟨⟨b', ζ'⟩, v', u'⟩ h
  have e : hoopScale b • hoopThick (ζ, v, u) = hoopScale b' • hoopThick (ζ', v', u') := h
  have h2 := hr b ζ v u
  rw [e, hr b' ζ' v' u'] at h2
  have hb : b = b' := by
    have := u.2.1; have := u.2.2; have := u'.2.1; have := u'.2.2
    cases b <;> cases b' <;> first | rfl | (norm_num [hoopScale] at h2; nlinarith)
  subst hb
  have h' := hoopThick_injective (smul_right_injective (ℂ × ℝ) (hoopScale_pos b).ne' e)
  simp only [Prod.mk.injEq] at h'
  obtain ⟨rfl, rfl, rfl⟩ := h'
  rfl

/-- The link of the two hoops. -/
def doubleHoopLink : doublePattern.Link where
  toFun := ⟨fun x => doubleHoopFun (doubleProj x), by
    exact (continuous_hoopScale.comp (continuous_fst.comp doubleProj.continuous)).smul
      ((show Continuous hoopFun by unfold hoopFun; fun_prop).comp
        (continuous_snd.comp doubleProj.continuous))⟩
  toFun_boundaryPoint e := e.1.elim
  mem_interior _ _ := by rw [ModelWithCorners.interior_eq_univ]; trivial
  tame := ⟨⟨fun q => doubleHoopThick (doubleProj q.1, q.2), by
      exact (continuous_hoopScale.comp (continuous_fst.comp (doubleProj.continuous.comp
        continuous_fst))).smul (continuous_hoopThick.comp ((continuous_snd.comp
          (doubleProj.continuous.comp continuous_fst)).prodMk continuous_snd))⟩,
    fun q q' hq => by
      have h' := doubleHoopThick_injective hq
      simp only [Prod.mk.injEq] at h'
      exact Prod.ext (doubleProj_injective h'.1) h'.2,
    fun x => congrArg (hoopScale (doubleProj x).1 • ·) (hoopThick_half (doubleProj x).2),
    fun e => e.1.elim⟩

/-- The sign of the centre of the disc `c`. -/
def side (c : Fin 2) : ℝ := if c = 0 then -1 else 1

theorem center_eq (c : Fin 2) : BasicClasper.center c = ((side c * 2 : ℝ) : ℂ) := by
  fin_cases c <;> simp [BasicClasper.center, side]

/-- The hoop `b` meets the disc `c` only at distance `2 * hoopScale b - 2` from its centre. -/
theorem eq_of_piece_eq_doubleHoopFun (c : Fin 2) (z : ConstituentKind.diskLeaf.model)
    (p : Bool × Circle) (h : PlaneClasper.piece .diskLeaf c z = doubleHoopFun p) :
    (z : ℂ) = ((side c * (2 * hoopScale p.1 - 2) : ℝ) : ℂ) := by
  obtain ⟨b, ζ⟩ := p
  have hn := PlaneClasper.norm_le_one_of_mem (.inr rfl) z
  have hab := abs_le.1 ((Complex.abs_re_le_norm (z : ℂ)).trans hn)
  have h1 : BasicClasper.center c + (z : ℂ) = hoopScale b • ((2 * (ζ : ℂ).re : ℝ) : ℂ) :=
    congrArg Prod.fst h
  have h2 : (0 : ℝ) = hoopScale b * (2 * (ζ : ℂ).im) := congrArg Prod.snd h
  have him0 : (ζ : ℂ).im = 0 := by
    rcases mul_eq_zero.1 h2.symm with h3 | h3
    · exact absurd h3 (hoopScale_pos b).ne'
    · linarith
  have hc := circle_re_sq_add_im_sq ζ
  rw [him0] at hc
  have hr : ((ζ : ℂ).re - 1) * ((ζ : ℂ).re + 1) = 0 := by nlinarith
  rw [center_eq] at h1
  have hre := congrArg Complex.re h1
  have him := congrArg Complex.im h1
  simp only [Complex.add_re, Complex.ofReal_re, Complex.smul_re, smul_eq_mul] at hre
  simp only [Complex.add_im, Complex.ofReal_im, Complex.smul_im, smul_eq_mul, mul_zero,
    zero_add] at him
  refine Complex.ext ?_ (by simpa using him)
  rw [Complex.ofReal_re]
  rcases mul_eq_zero.1 hr with h3 | h3
  · rw [show (ζ : ℂ).re = 1 by linarith] at hre
    fin_cases c <;> cases b <;> norm_num [side, hoopScale] at hre ⊢ <;> linarith
  · rw [show (ζ : ℂ).re = -1 by linarith] at hre
    fin_cases c <;> cases b <;> norm_num [side, hoopScale] at hre ⊢ <;> linarith

/-- The point in which the hoop `b` meets the disc `c`. -/
def crossing (c : Fin 2) (b : Bool) : ConstituentKind.diskLeaf.model :=
  ⟨((side c * (2 * hoopScale b - 2) : ℝ) : ℂ), mem_closedBall_zero_iff.2 (by
    rw [Complex.norm_real, Real.norm_eq_abs]
    fin_cases c <;> cases b <;> norm_num [side, hoopScale])⟩

theorem norm_crossing_lt (c : Fin 2) (b : Bool) : ‖(crossing c b : ℂ)‖ < 1 := by
  rw [show (crossing c b : ℂ) = ((side c * (2 * hoopScale b - 2) : ℝ) : ℂ) from rfl,
    Complex.norm_real, Real.norm_eq_abs]
  fin_cases c <;> cases b <;> norm_num [side, hoopScale]

theorem piece_crossing (c : Fin 2) (b : Bool) :
    PlaneClasper.piece .diskLeaf c (crossing c b) =
      (((side c * (2 * hoopScale b) : ℝ) : ℂ), (0 : ℝ)) := by
  show (BasicClasper.center c + ((side c * (2 * hoopScale b - 2) : ℝ) : ℂ), (0 : ℝ)) = _
  rw [center_eq, ← Complex.ofReal_add, show side c * 2 + side c * (2 * hoopScale b - 2) =
    side c * (2 * hoopScale b) by ring]

/-- The hoop `b` near the crossing, parametrised by its height. -/
def crossingShift (c : Fin 2) (b : Bool) : C(I, ℂ) :=
  ⟨fun s => (side c * (Real.sqrt ((2 * hoopScale b) ^ 2 - ((s : ℝ) - 1 / 2) ^ 2) -
    2 * hoopScale b) : ℝ), by fun_prop⟩

theorem crossingShift_half (c : Fin 2) (b : Bool) :
    crossingShift c b ⟨1 / 2, by norm_num, by norm_num⟩ = 0 := by
  simp [crossingShift, (hoopScale_pos b).le]

theorem crossingShift_mem (c : Fin 2) (b : Bool) (s : I) :
    (BasicClasper.center c + (crossing c b : ℂ) + crossingShift c b s, (s : ℝ) - 1 / 2) ∈
      range doubleHoopLink.toFun := by
  have hk := hoopScale_pos b
  have hk1 : 1 ≤ hoopScale b := by cases b <;> norm_num [hoopScale]
  set k : ℝ := hoopScale b with hkd
  set h : ℝ := (s : ℝ) - 1 / 2 with hh
  have hb : h ^ 2 ≤ (2 * k) ^ 2 := by nlinarith [s.2.1, s.2.2]
  set r : ℝ := Real.sqrt ((2 * k) ^ 2 - h ^ 2) with hrd
  have hs : r ^ 2 = (2 * k) ^ 2 - h ^ 2 := Real.sq_sqrt (by linarith)
  have hsg2 : side c ^ 2 = 1 := by fin_cases c <;> norm_num [side]
  have hm : ((side c * r / (2 * k) : ℝ) : ℂ) + ((h / (2 * k) : ℝ) : ℂ) * Complex.I ∈
      Metric.sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
      norm_sq_eq_re_sq_add_im_sq]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_re, Complex.I_im, mul_zero,
      mul_one, add_zero, zero_add]
    rw [div_pow, div_pow, mul_pow, hsg2, hs]
    field_simp
    ring
  refine ⟨Sum.inl ⟨b, ⟨_, hm⟩⟩, ?_⟩
  show k • hoopFun ⟨_, hm⟩ = (BasicClasper.center c +
    ((side c * (2 * k - 2) : ℝ) : ℂ) + ((side c * (r - 2 * k) : ℝ) : ℂ), h)
  rw [center_eq, ← Complex.ofReal_add, ← Complex.ofReal_add]
  set ζ : Circle := ⟨_, hm⟩
  have e1 : (ζ : ℂ).re = side c * r / (2 * k) := by
    show (((side c * r / (2 * k) : ℝ) : ℂ) + ((h / (2 * k) : ℝ) : ℂ) * Complex.I).re = _
    rw [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]
  have e2 : (ζ : ℂ).im = h / (2 * k) := by
    show (((side c * r / (2 * k) : ℝ) : ℂ) + ((h / (2 * k) : ℝ) : ℂ) * Complex.I).im = _
    rw [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add]
  refine Prod.ext ?_ ?_
  · show k • ((2 * (ζ : ℂ).re : ℝ) : ℂ) = _
    rw [Complex.real_smul, ← Complex.ofReal_mul, e1]
    congr 1
    field_simp
    ring
  · show k * (2 * (ζ : ℂ).im) = h
    rw [e2]
    field_simp

/-- The I-shaped clasper whose two disk-leaves each meet the two hoops. -/
def doubleHoopClasper : Clasper doubleHoopLink where
  Constituent := Fin 2
  kind _ := .diskLeaf
  Edge := Unit
  target := PlaneClasper.target
  piece := PlaneClasper.piece .diskLeaf
  piece_tame := diskClasper.piece_tame
  band _ := PlaneClasper.band
  piece_injective := diskClasper.piece_injective
  band_injective := diskClasper.band_injective
  end_mem := diskClasper.end_mem
  band_meets := diskClasper.band_meets
  mem_interior := diskClasper.mem_interior
  disjoint_link := ⟨fun _ _ _ h => absurd rfl h, fun _ p x h => by
    have h2 : (0 : ℝ) = hoopScale (doubleProj x).1 * (2 * ((doubleProj x).2 : ℂ).im) :=
      congrArg Prod.snd h
    have h0 : bandFun p = hoopScale (doubleProj x).1 • hoopFun (doubleProj x).2 := h
    have h1 : (bandFun p).1.re =
        hoopScale (doubleProj x).1 * (2 * ((doubleProj x).2 : ℂ).re) := by
      simpa [hoopFun] using congrArg (fun q : ℂ × ℝ => q.1.re) h0
    have him : ((doubleProj x).2 : ℂ).im = 0 := by
      rcases mul_eq_zero.1 h2.symm with h3 | h3
      · exact absurd h3 (hoopScale_pos _).ne'
      · linarith
    have hc := circle_re_sq_add_im_sq (doubleProj x).2
    rw [him] at hc
    simp only [bandFun_re] at h1
    have ha0 : 0 < bandA p.2 := Real.sqrt_pos.2 (by nlinarith [bandY_sq_le p.2])
    have ha1 := bandA_le_one p.2
    have hS : (1 - 2 * (p.1 : ℝ)) ^ 2 ≤ 1 := by nlinarith [p.1.2.1, p.1.2.2]
    have hA : (bandA p.2 - 2) ^ 2 < 4 := by nlinarith
    have hk : 1 ≤ hoopScale (doubleProj x).1 := by
      cases (doubleProj x).1 <;> norm_num [hoopScale]
    have hX : 4 ≤ ((bandA p.2 - 2) * (1 - 2 * (p.1 : ℝ))) ^ 2 := by
      have hre : ((doubleProj x).2 : ℂ).re ^ 2 = 1 := by linarith [hc]
      have hk2 : 1 ≤ hoopScale (doubleProj x).1 ^ 2 := by nlinarith
      calc (4 : ℝ) ≤ 4 * hoopScale (doubleProj x).1 ^ 2 := by linarith
        _ = _ := by rw [h1]; linear_combination (-4 * hoopScale (doubleProj x).1 ^ 2) * hre
    rw [mul_pow] at hX
    nlinarith [mul_le_mul_of_nonneg_left hS (sq_nonneg (bandA p.2 - 2))]⟩
  diskLeaf_meets c _ := by
    refine ⟨(finite_range (crossing c)).subset ?_, ?_⟩
    · rintro z ⟨x, hx⟩
      exact ⟨(doubleProj x).1, Subtype.ext (eq_of_piece_eq_doubleHoopFun c z _ hx).symm⟩
    · intro z x hx
      obtain rfl : z = crossing c (doubleProj x).1 :=
        Subtype.ext (eq_of_piece_eq_doubleHoopFun c z _ hx)
      generalize (doubleProj x).1 = b
      refine ⟨norm_crossing_lt c b, ⟨fun q => (BasicClasper.center c + (q.1 : ℂ) +
        crossingShift c b q.2, (q.2 : ℝ) - 1 / 2), by fun_prop⟩, ?_, fun w => ?_, fun s => ?_⟩
      · rintro ⟨w, s⟩ ⟨w', s'⟩ h
        simp only [ContinuousMap.coe_mk, Prod.mk.injEq] at h
        obtain rfl : s = s' := Subtype.ext (by linarith [h.2])
        exact Prod.ext (Subtype.ext (add_left_cancel (add_right_cancel h.1))) rfl
      · simp only [ContinuousMap.coe_mk, crossingShift_half, add_zero]
        exact Prod.ext rfl (by norm_num; rfl)
      · exact crossingShift_mem c b s
  card_ends := diskClasper.card_ends
  output := diskClasper.output
  target_output := diskClasper.target_output

theorem crossing_mem_range (c : Fin 2) (b : Bool) :
    PlaneClasper.piece .diskLeaf c (crossing c b) ∈
      range (doubleHoopClasper.piece c) ∩ range doubleHoopLink.toFun := by
  obtain ⟨y, hy⟩ := crossingShift_mem c b ⟨1 / 2, by norm_num, by norm_num⟩
  refine ⟨mem_range_self _, y, hy.trans ?_⟩
  rw [crossingShift_half, add_zero]
  exact Prod.ext rfl (by norm_num; rfl)

/-- Every disk-leaf of the clasper meets the link in two points. -/
theorem two_le_meets_doubleHoopClasper (c : Fin 2) :
    ∃ p q, p ≠ q ∧ p ∈ range (doubleHoopClasper.piece c) ∩ range doubleHoopLink.toFun ∧
      q ∈ range (doubleHoopClasper.piece c) ∩ range doubleHoopLink.toFun := by
  refine ⟨_, _, ?_, crossing_mem_range c false, crossing_mem_range c true⟩
  rw [piece_crossing, piece_crossing]
  intro h
  have h' := congrArg (fun q : ℂ × ℝ => q.1.re) h
  fin_cases c <;> norm_num [side, hoopScale] at h'

/-- A strict tree clasper whose disk-leaves all meet the link, each in two points, is not simple:
it is not enough that every disk-leaf meets the link. -/
theorem doubleHoopClasper_isStrictTree_and_not_isSimpleTree :
    doubleHoopClasper.IsStrictTree ∧
      (∀ c, (range (doubleHoopClasper.piece c) ∩ range doubleHoopLink.toFun).Nonempty) ∧
        ¬ doubleHoopClasper.IsSimpleTree := by
  have hconn : IsConnected doubleHoopClasper.surface :=
    isConnected_surface (κ := .diskLeaf) (.inr rfl)
  have hmem : ∀ (K : doubleHoopClasper.Component) (c : Fin 2), c ∈ K.constituents := fun K c =>
    mem_constituents (κ := .diskLeaf) (.inr rfl) ⟨K.carrier, K.exists_eq⟩ c
  refine ⟨⟨hconn, fun K => ⟨⟨component_isTree (κ := .diskLeaf) (.inr rfl) ⟨K.carrier, K.exists_eq⟩,
    (0 : Fin 2), hmem K 0, rfl⟩, fun _ _ => (by decide : ConstituentKind.diskLeaf ≠ .leaf)⟩⟩,
    fun c => ?_, fun h => ?_⟩
  · obtain ⟨p, -, -, hp, -⟩ := two_le_meets_doubleHoopClasper c
    exact ⟨p, hp⟩
  · obtain ⟨x, hx⟩ := hconn.nonempty
    obtain ⟨-, w, hw⟩ := (h.2 ⟨_, x, hx, rfl⟩).2 (0 : Fin 2) (hmem _ 0) rfl
    obtain ⟨p, q, hpq, hp, hq⟩ := two_le_meets_doubleHoopClasper 0
    rw [hw] at hp hq
    exact hpq (hp.trans hq.symm)

/-- In `ℂ × ℝ` a strict tree clasper whose disk-leaves all meet the link need not be simple. -/
theorem not_forall_isSimpleTree_of_meets :
    ¬ ∀ (P : LinkPattern 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ)) (γ : P.Link) (G : Clasper γ), G.IsStrictTree →
      (∀ c, G.kind c = .diskLeaf → (range (G.piece c) ∩ range γ.toFun).Nonempty) →
        G.IsSimpleTree := fun h =>
  doubleHoopClasper_isStrictTree_and_not_isSimpleTree.2.2
    (h _ _ doubleHoopClasper doubleHoopClasper_isStrictTree_and_not_isSimpleTree.1
      fun c _ => doubleHoopClasper_isStrictTree_and_not_isSimpleTree.2.1 c)




def ht (b : Bool) : ℝ := if b then 10 else 0

theorem ht_injective : Function.Injective ht := by
  intro a b h
  cases a <;> cases b <;> first | rfl | (norm_num [ht] at h)

def liftBand (h : ℝ) : EmbeddedBand 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) :=
  SmoothBandKit.ofPlaneMap (fun q => PlaneClasper.bandPlane q + ((0 : ℂ), h))
    (fun p => (contDiffAt_bandPlane p).add contDiffAt_const)
    (fun p => by rw [fderiv_add_const]; exact fderiv_bandPlane_injective p)
    (fun p q hpq => bandFun_injective (add_right_cancel
      (show PlaneClasper.bandPlane (SmoothBandKit.squareIncl p) + ((0 : ℂ), h) =
        PlaneClasper.bandPlane (SmoothBandKit.squareIncl q) + ((0 : ℂ), h) from hpq)))

theorem liftBand_apply (h : ℝ) (p : I × I) :
    (liftBand h).toFun p = bandFun p + ((0 : ℂ), h) := rfl

theorem simplyConnectedSpace_range_band (β : EmbeddedBand 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ)) :
    SimplyConnectedSpace (range β.toFun) := by
  have : ContractibleSpace I :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, left_mem_Icc.2 zero_le_one⟩
  have : ContractibleSpace (range β.toFun) := β.isEmbedding.toHomeomorph.symm.contractibleSpace
  infer_instance

def pairPiece (c : Fin 2 × Bool) : C(ConstituentKind.diskLeaf.model, ℂ × ℝ) :=
  ⟨fun z => PlaneClasper.piece .diskLeaf c.1 z + ((0 : ℂ), ht c.2),
    (PlaneClasper.piece .diskLeaf c.1).continuous.add continuous_const⟩

def pairClasper : Clasper PlaneClasper.link where
  Constituent := Fin 2 × Bool
  kind _ := .diskLeaf
  Edge := Bool
  target x := (PlaneClasper.target ((), x.2), x.1)
  piece := pairPiece
  piece_tame c := ⟨⟨fun q => (BasicClasper.center c.1 + (q.1 : ℂ), (q.2 : ℝ) - 1 / 2 + ht c.2),
      by fun_prop⟩, by
    rintro ⟨z, u⟩ ⟨z', u'⟩ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [ContinuousMap.coe_mk] at h1 h2
    refine Prod.ext (Subtype.ext (add_left_cancel h1)) (Subtype.ext ?_)
    linarith, fun z => by
    refine Prod.ext ?_ ?_
    · simp [pairPiece, PlaneClasper.piece]
    · simp [pairPiece, PlaneClasper.piece]⟩
  band b := liftBand (ht b)
  piece_injective := by
    rintro ⟨c, z⟩ ⟨c', z'⟩ h
    have h2 := congrArg Prod.snd h
    have h1 := congrArg Prod.fst h
    simp only [pairPiece, PlaneClasper.piece, ContinuousMap.coe_mk, Prod.snd_add, Prod.fst_add,
      zero_add, add_zero] at h1 h2
    have hb : c.2 = c'.2 := ht_injective h2
    have hd := diskClasper.piece_injective (a₁ := ⟨c.1, z⟩) (a₂ := ⟨c'.1, z'⟩)
      (show (BasicClasper.center c.1 + (z : ℂ), (0 : ℝ)) =
        (BasicClasper.center c'.1 + (z' : ℂ), 0) from Prod.ext h1 rfl)
    obtain ⟨c1, b1⟩ := c
    obtain ⟨c1', b1'⟩ := c'
    simp only at hb
    subst hb
    cases hd
    rfl
  band_injective := by
    rintro ⟨b, p⟩ ⟨b', q⟩ h
    have h2 := congrArg Prod.snd h
    simp only [liftBand_apply, Prod.snd_add] at h2
    have hb : b = b' := ht_injective (by simpa [bandFun] using h2)
    subst hb
    exact Prod.ext rfl (bandFun_injective (add_right_cancel (b := ((0 : ℂ), ht b))
      (by simpa only [liftBand_apply] using h)))
  end_mem e b t := by
    obtain ⟨z, hz, h⟩ := diskClasper.end_mem () b t
    refine ⟨z, hz, ?_⟩
    show PlaneClasper.piece .diskLeaf (PlaneClasper.target ((), b)) z + ((0 : ℂ), ht e) =
      bandFun (if b then 1 else 0, t) + ((0 : ℂ), ht e)
    rw [show PlaneClasper.piece .diskLeaf (PlaneClasper.target ((), b)) z =
      bandFun (if b then 1 else 0, t) from h]
  band_meets e p c z h := by
    have h2 := congrArg Prod.snd h
    simp only [liftBand_apply, pairPiece, PlaneClasper.piece, ContinuousMap.coe_mk,
      Prod.snd_add] at h2
    have he : e = c.2 := ht_injective (by simpa [bandFun] using h2)
    have h' : bandFun p = PlaneClasper.piece .diskLeaf c.1 z := by
      have := congrArg (fun x : ℂ × ℝ => x - ((0 : ℂ), ht e)) h
      simpa [liftBand_apply, pairPiece, he] using this
    rcases diskClasper.band_meets () p c.1 z h' with ⟨hp, hc⟩ | ⟨hp, hc⟩
    · exact Or.inl ⟨hp, Prod.ext hc he⟩
    · exact Or.inr ⟨hp, Prod.ext hc he⟩
  mem_interior := by
    rw [ModelWithCorners.interior_eq_univ]
    exact ⟨fun _ _ => trivial, fun _ _ => trivial⟩
  disjoint_link := ⟨fun _ _ x _ => isEmptyElim x, fun _ _ x => isEmptyElim x⟩
  diskLeaf_meets _ _ :=
    ⟨Set.finite_empty.subset fun _ ⟨x, _⟩ => isEmptyElim x, fun _ x _ => isEmptyElim x⟩
  card_ends c := by
    rw [Nat.card_eq_fintype_card]
    obtain ⟨c, b⟩ := c
    fin_cases c <;> cases b <;> decide
  output c := absurd c.2 (by decide)
  target_output c := absurd c.2 (by decide)

theorem exists_ht_of_mem_surface {y : ℂ × ℝ} (hy : y ∈ pairClasper.surface) :
    ∃ b, y.2 = ht b := by
  rcases hy with hy | hy
  · obtain ⟨c, z, rfl⟩ := mem_iUnion.1 hy
    exact ⟨c.2, show (0 : ℝ) + ht c.2 = ht c.2 from zero_add _⟩
  · obtain ⟨e, p, rfl⟩ := mem_iUnion.1 hy
    exact ⟨e, by simp [pairClasper, liftBand_apply, bandFun]⟩

theorem snd_eq_of_isPreconnected {C : Set (ℂ × ℝ)} (hC : IsPreconnected C)
    (hCS : C ⊆ pairClasper.surface) {x y : ℂ × ℝ} (hx : x ∈ C) (hy : y ∈ C) : x.2 = y.2 := by
  have hT : IsPreconnected (Prod.snd '' C) := hC.image _ continuous_snd.continuousOn
  obtain ⟨b, hb⟩ := exists_ht_of_mem_surface (hCS hx)
  obtain ⟨b', hb'⟩ := exists_ht_of_mem_surface (hCS hy)
  have h5 : (5 : ℝ) ∉ Prod.snd '' C := by
    rintro ⟨w, hw, h⟩
    obtain ⟨b'', hb''⟩ := exists_ht_of_mem_surface (hCS hw)
    rw [h] at hb''
    cases b'' <;> norm_num [ht] at hb''
  cases b <;> cases b'
  · rw [hb, hb']
  · exact absurd (hT.Icc_subset (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
      (by rw [hb, hb']; norm_num [ht])) h5
  · exact absurd (hT.Icc_subset (mem_image_of_mem _ hy) (mem_image_of_mem _ hx)
      (by rw [hb, hb']; norm_num [ht])) h5
  · rw [hb, hb']

def copySet (b : Bool) : Set (ℂ × ℝ) := (· + ((0 : ℂ), ht b)) '' diskClasper.surface

theorem isConnected_copySet (b : Bool) : IsConnected (copySet b) :=
  (isConnected_surface (κ := .diskLeaf) (.inr rfl)).image _ (by fun_prop)

theorem copySet_subset (b : Bool) : copySet b ⊆ pairClasper.surface := by
  rintro _ ⟨y, hy, rfl⟩
  rcases hy with hy | hy
  · obtain ⟨c, z, rfl⟩ := mem_iUnion.1 hy
    exact Or.inl (mem_iUnion.2 ⟨(c, b), z, rfl⟩)
  · obtain ⟨e, p, rfl⟩ := mem_iUnion.1 hy
    exact Or.inr (mem_iUnion.2 ⟨b, p, rfl⟩)

theorem mem_copySet {x : ℂ × ℝ} (hx : x ∈ pairClasper.surface) {b : Bool} (hb : x.2 = ht b) :
    x ∈ copySet b := by
  rcases hx with hx | hx
  · obtain ⟨c, z, rfl⟩ := mem_iUnion.1 hx
    have : c.2 = b := ht_injective (by rw [← hb]; exact (zero_add (ht c.2)).symm)
    obtain ⟨c1, c2⟩ := c
    simp only at this
    subst this
    exact ⟨PlaneClasper.piece .diskLeaf c1 z, Or.inl (mem_iUnion.2 ⟨c1, z, rfl⟩), rfl⟩
  · obtain ⟨e, p, rfl⟩ := mem_iUnion.1 hx
    have : e = b := ht_injective (by simpa [pairClasper, liftBand_apply, bandFun] using hb)
    subst this
    exact ⟨bandFun p, Or.inr (mem_iUnion.2 ⟨(), p, rfl⟩), rfl⟩

theorem pairClasper_component_isTree (K : pairClasper.Component) : K.IsTree := by
  obtain ⟨x, hx, hK⟩ := K.exists_eq
  obtain ⟨b, hb⟩ := exists_ht_of_mem_surface hx
  refine ⟨fun _ _ => (by decide : ConstituentKind.diskLeaf ≠ .box), ?_⟩
  have hn : pairClasper.kindSet .node = ∅ :=
    iUnion_eq_empty.2 fun _ => iUnion_eq_empty.2 fun h =>
      absurd h (by decide : ConstituentKind.diskLeaf ≠ .node)
  have hsub : copySet b ⊆ K.carrier := by
    rw [hK]
    exact (isConnected_copySet b).isPreconnected.subset_connectedComponentIn
      (mem_copySet hx hb) (copySet_subset b)
  have key : K.carrier ∩ (pairClasper.kindSet .node ∪ pairClasper.edgeSet) =
      range (liftBand (ht b)).toFun := by
    rw [hn, empty_union]
    apply Subset.antisymm
    · rintro y ⟨hyK, hyE⟩
      obtain ⟨e, p, rfl⟩ := mem_iUnion.1 hyE
      have hC := isPreconnected_connectedComponentIn (F := pairClasper.surface) (x := x)
      rw [← hK] at hC
      have hxy := snd_eq_of_isPreconnected hC (hK ▸ connectedComponentIn_subset _ _)
        (hK ▸ mem_connectedComponentIn hx) hyK
      have he : e = b := ht_injective (by
        rw [← hb, hxy]; simp [pairClasper, liftBand_apply, bandFun])
      subst he
      exact mem_range_self _
    · rintro y ⟨p, rfl⟩
      exact ⟨hsub ⟨bandFun p, Or.inr (mem_iUnion.2 ⟨(), p, rfl⟩), rfl⟩,
        mem_iUnion.2 ⟨b, p, rfl⟩⟩
  rw [key]
  exact simplyConnectedSpace_range_band _

def copyPoint (b : Bool) : ℂ × ℝ :=
  pairClasper.piece ((0 : Fin 2), b) ⟨0, Metric.mem_closedBall_self zero_le_one⟩

theorem copyPoint_mem (b : Bool) : copyPoint b ∈ pairClasper.surface :=
  Or.inl (mem_iUnion.2 ⟨_, _, rfl⟩)

theorem copyPoint_snd (b : Bool) : (copyPoint b).2 = ht b :=
  show (0 : ℝ) + ht b = ht b from zero_add _

theorem exists_copySet_subset (K : pairClasper.Component) : ∃ b, copySet b ⊆ K.carrier := by
  obtain ⟨x, hx, hK⟩ := K.exists_eq
  obtain ⟨b, hb⟩ := exists_ht_of_mem_surface hx
  refine ⟨b, ?_⟩
  rw [hK]
  exact (isConnected_copySet b).isPreconnected.subset_connectedComponentIn
    (mem_copySet hx hb) (copySet_subset b)

theorem pairClasper_isStrictForest : (∀ K : pairClasper.Component, K.IsStrict) := fun K => by
  obtain ⟨b, hb⟩ := exists_copySet_subset K
  refine ⟨⟨pairClasper_component_isTree K, ((0 : Fin 2), b), ?_, rfl⟩,
    fun _ _ => (by decide : ConstituentKind.diskLeaf ≠ .leaf)⟩
  rintro _ ⟨z, rfl⟩
  exact hb ⟨PlaneClasper.piece .diskLeaf 0 z, Or.inl (mem_iUnion.2 ⟨(0 : Fin 2), z, rfl⟩), rfl⟩

theorem pairClasper_isForest : (∀ K : pairClasper.Component, K.IsTree) := pairClasper_component_isTree

theorem pairClasper_not_isTree : ¬ pairClasper.IsTree := by
  intro h
  have := snd_eq_of_isPreconnected h.1.isPreconnected subset_rfl (copyPoint_mem false)
    (copyPoint_mem true)
  rw [copyPoint_snd, copyPoint_snd] at this
  norm_num [ht] at this

theorem pairClasper_two_components :
    ∃ K₀ K₁ : pairClasper.Component, K₀.carrier ≠ K₁.carrier := by
  refine ⟨⟨_, _, copyPoint_mem false, rfl⟩, ⟨_, _, copyPoint_mem true, rfl⟩, fun h => ?_⟩
  have h' : connectedComponentIn pairClasper.surface (copyPoint false) =
      connectedComponentIn pairClasper.surface (copyPoint true) := h
  have h1 : copyPoint true ∈ connectedComponentIn pairClasper.surface (copyPoint false) := by
    rw [h']; exact mem_connectedComponentIn (copyPoint_mem true)
  have := snd_eq_of_isPreconnected isPreconnected_connectedComponentIn
    (connectedComponentIn_subset _ _) (mem_connectedComponentIn (copyPoint_mem false)) h1
  rw [copyPoint_snd, copyPoint_snd] at this
  norm_num [ht] at this

theorem pairClasper_iInf_degree : (⨅ K : pairClasper.Component, (K.degree : ℕ∞)) = 1 := by
  have hK : ∀ K : pairClasper.Component, K.degree = 1 := fun K => by
    have : IsEmpty {c // c ∈ K.constituents ∧ pairClasper.kind c = .node} :=
      ⟨fun c => (by decide : ConstituentKind.diskLeaf ≠ .node) c.2.2⟩
    simp [Clasper.Component.degree]
  have : Nonempty pairClasper.Component := ⟨⟨_, _, copyPoint_mem false, rfl⟩⟩
  simp only [hK, Nat.cast_one]
  exact iInf_const

/-- Two disjoint I-shaped claspers with disk-leaves form an admissible forest. -/
theorem pairClasper_isAdmissibleForest : (∀ K : pairClasper.Component, K.IsAdmissible) := fun K =>
  (pairClasper_isStrictForest K).1

/-- A strict forest with two components is not a strict tree. -/
theorem pairClasper_not_isStrictTree : ¬ pairClasper.IsStrictTree := fun h =>
  pairClasper_not_isTree ⟨h.1, fun K => (h.2 K).1.1⟩

/-- Two leaves joined by a band: a tree, and no strict tree, for want of a disk-leaf. -/
theorem leafClasper_not_isStrictTree : ¬ leafClasper.IsStrictTree := fun h =>
  leafClasper_isTree_and_not_isAdmissibleForest.2 fun K => (h.2 K).1

/-- Every component of the tetrahedral clasper with four boxes holds a box, so none of them is a
tree component. -/
theorem tetrahedralBox_component_not_isTree
    (K : (TetrahedralClasper.clasper .box rfl).Component) : ¬ K.IsTree := fun h => by
  obtain ⟨c, hc⟩ := TetrahedralClasper.exists_range_piece_subset .box rfl K
  exact h.1 c hc rfl

/-- The tetrahedral clasper with four boxes has a component. -/
def tetrahedralBoxComponent : (TetrahedralClasper.clasper .box rfl).Component :=
  ⟨connectedComponentIn (TetrahedralClasper.clasper .box rfl).surface
      ((TetrahedralClasper.clasper .box rfl).piece (0 : Fin 4)
        ⟨0, Metric.mem_closedBall_self zero_le_one⟩),
    _, Or.inl (mem_iUnion.2 ⟨(0 : Fin 4), mem_range_self _⟩), rfl⟩

/-- A clasper with boxes is no forest clasper. -/
theorem tetrahedralBox_not_isForest : ¬ (∀ K : (TetrahedralClasper.clasper .box rfl).Component, K.IsTree) :=
  fun h => tetrahedralBox_component_not_isTree tetrahedralBoxComponent (h _)

/-- A clasper with boxes is no tree clasper. -/
theorem tetrahedralBox_not_isTree : ¬ (TetrahedralClasper.clasper .box rfl).IsTree :=
  fun h => tetrahedralBox_not_isForest h.2

end Clasper.DiskBandExample

namespace Clasper.TetrahedronExample

open Set unitInterval TetrahedralClasper

/-- The tetrahedral clasper with four nodes. -/
abbrev nodeTetrahedron : Clasper TetrahedralClasper.γ₀ := clasper .node rfl

/-- The band from the node `0` to the node `1`. -/
abbrev firstBand : Set (ℂ × ℝ) := range (bandFun 0)

/-- The nodes, with the bands other than the first. -/
def restPieces : Set (ℂ × ℝ) :=
  (⋃ c, range (nodeTetrahedron.piece c)) ∪ ⋃ e ∈ {e : Fin 6 | e ≠ 0}, range (bandFun e)

theorem isPathConnected_range_node (c : Fin 4) :
    IsPathConnected (range (nodeTetrahedron.piece c)) := by
  have : PathConnectedSpace (nodeTetrahedron.kind c).model :=
    isPathConnected_iff_pathConnectedSpace.1
      ((convex_closedBall (0 : ℂ) 1).isPathConnected ⟨0, Metric.mem_closedBall_self zero_le_one⟩)
  exact isPathConnected_range (ContinuousMap.continuous _)

theorem isPathConnected_range_bandFun (e : Fin 6) : IsPathConnected (range (bandFun e)) :=
  have : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.1
    ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, le_rfl, zero_le_one⟩)
  have : PathConnectedSpace (I × I) :=
    ⟨⟨(0, 0)⟩, fun a b => ⟨(PathConnectedSpace.somePath a.1 b.1).prod
      (PathConnectedSpace.somePath a.2 b.2)⟩⟩
  isPathConnected_range (continuous_bandFun e)

/-- A band meets the nodes at its two ends. -/
theorem bandFun_end_mem (e : Fin 6) (b : Bool) (t : I) :
    ∃ c, (if b then hi e else lo e) = c ∧
      bandFun e (if b then 1 else 0, t) ∈ range (nodeTetrahedron.piece c) := by
  obtain ⟨z, -, hz⟩ := nodeTetrahedron.end_mem e b t
  exact ⟨_, rfl, z, hz⟩

theorem isPathConnected_linked (e : Fin 6) :
    IsPathConnected (range (nodeTetrahedron.piece (lo e)) ∪ range (bandFun e) ∪
      range (nodeTetrahedron.piece (hi e))) := by
  obtain ⟨_, rfl, h0⟩ := bandFun_end_mem e false 0
  obtain ⟨_, rfl, h1⟩ := bandFun_end_mem e true 0
  refine ((isPathConnected_range_node _).union (isPathConnected_range_bandFun e)
    ⟨_, h0, mem_range_self _⟩).union (isPathConnected_range_node _) ?_
  exact ⟨_, Or.inr (mem_range_self _), h1⟩

/-- The path through the nodes `0`, `2` and `1`. -/
def detour : Set (ℂ × ℝ) :=
  (range (nodeTetrahedron.piece (lo 1)) ∪ range (bandFun 1) ∪
      range (nodeTetrahedron.piece (hi 1))) ∪
    (range (nodeTetrahedron.piece (lo 3)) ∪ range (bandFun 3) ∪
      range (nodeTetrahedron.piece (hi 3)))

theorem isPathConnected_detour : IsPathConnected detour :=
  (isPathConnected_linked 1).union (isPathConnected_linked 3)
    ⟨nodeTetrahedron.piece (hi 1) ⟨0, Metric.mem_closedBall_self zero_le_one⟩,
      Or.inr (mem_range_self _), Or.inr (mem_range_self _)⟩

theorem detour_subset : detour ⊆ restPieces := by
  have hc : ∀ c, range (nodeTetrahedron.piece c) ⊆ restPieces := fun c =>
    (subset_iUnion (fun c => range (nodeTetrahedron.piece c)) c).trans subset_union_left
  have he : ∀ e : Fin 6, e ≠ 0 → range (bandFun e) ⊆ restPieces := fun e h x hx =>
    Or.inr (mem_iUnion₂.2 ⟨e, h, hx⟩)
  exact union_subset (union_subset (union_subset (hc _) (he 1 (by decide))) (hc _))
    (union_subset (union_subset (hc _) (he 3 (by decide))) (hc _))

theorem isClosed_restPieces : IsClosed restPieces :=
  (isClosed_iUnion_of_finite fun c =>
      have : CompactSpace (nodeTetrahedron.kind c).model :=
        isCompact_iff_compactSpace.1 (isCompact_closedBall (0 : ℂ) 1)
      ((isCompact_range (ContinuousMap.continuous _)).isClosed :
        IsClosed (range (nodeTetrahedron.piece c)))).union
    ((Set.toFinite _).isClosed_biUnion fun e _ =>
      (isCompact_range (continuous_bandFun e)).isClosed)

theorem surface_subset : nodeTetrahedron.surface ⊆ firstBand ∪ restPieces := by
  rintro x (hx | hx)
  · exact Or.inr (Or.inl hx)
  · obtain ⟨e, he⟩ := mem_iUnion.1 hx
    by_cases h : e = (0 : Fin 6)
    · subst h; exact Or.inl he
    · exact Or.inr (Or.inr (mem_iUnion₂.2 ⟨e, h, he⟩))

/-- The first band meets the rest at integral heights only. -/
theorem exists_int_height {x : ℂ × ℝ} (h : x ∈ firstBand) (h' : x ∈ restPieces) :
    ∃ n : ℤ, x.2 = n := by
  rcases h' with h' | h'
  · obtain ⟨c, z, rfl⟩ := mem_iUnion.1 h'
    exact ⟨((show Fin 4 from c).val : ℤ), (Int.cast_natCast (show Fin 4 from c).val).symm⟩
  · obtain ⟨e, he, p, hp⟩ := mem_iUnion₂.1 h'
    obtain ⟨q, hq⟩ := h
    have : (e, p) = ((0 : Fin 6), q) := nodeTetrahedron.band_injective (hp.trans hq.symm)
    exact absurd (Prod.mk.inj this).1 he

open Classical in
/-- Going once around the circle along the first band, and constant elsewhere. -/
def windingMap (x : ℂ × ℝ) : Circle :=
  if x ∈ firstBand then Circle.exp (2 * Real.pi * x.2) else 1

theorem windingMap_rest {x : ℂ × ℝ} (h : x ∈ restPieces) : windingMap x = 1 := by
  unfold windingMap
  split
  · next hb =>
    obtain ⟨n, hn⟩ := exists_int_height hb h
    rw [hn, Circle.exp_two_pi_mul_int]
  · rfl

theorem continuousOn_windingMap : ContinuousOn windingMap (firstBand ∪ restPieces) :=
  ContinuousOn.union_of_isClosed
    ((Circle.exp.continuous.comp (by fun_prop : Continuous fun x : ℂ × ℝ =>
      2 * Real.pi * x.2)).continuousOn.congr fun x hx => if_pos hx)
    (continuousOn_const.congr fun x hx => windingMap_rest hx)
    (isCompact_range (continuous_bandFun 0)).isClosed isClosed_restPieces

/-- The nodes and edges of the tetrahedron run around a loop, so they do not form a simply
connected set. -/
theorem not_simplyConnectedSpace_of_subset {S : Set (ℂ × ℝ)}
    (hS : S ⊆ firstBand ∪ restPieces) (hb : firstBand ⊆ S) (hd : detour ⊆ S) :
    ¬ SimplyConnectedSpace S := fun _ => by
  let F : C(S, Circle) :=
    ⟨fun x => windingMap x.1, (continuousOn_windingMap.mono hS).domRestrict⟩
  have h0 : bandFun 0 (0, 0) ∈ detour := by
    obtain ⟨_, rfl, h⟩ := bandFun_end_mem 0 false 0
    exact Or.inl (Or.inl (Or.inl h))
  have h1 : bandFun 0 (1, 0) ∈ detour := by
    obtain ⟨_, rfl, h⟩ := bandFun_end_mem 0 true 0
    exact Or.inr (Or.inl (Or.inl h))
  obtain ⟨γ, hγ⟩ := isPathConnected_detour.joinedIn _ h0 _ h1
  let p₁ : Path (⟨bandFun 0 (0, 0), hd h0⟩ : S) ⟨bandFun 0 (1, 0), hd h1⟩ :=
    { toFun := fun s => ⟨bandFun 0 (s, 0), hb (mem_range_self _)⟩
      continuous_toFun := ((continuous_bandFun 0).comp (by fun_prop)).subtype_mk _
      source' := rfl
      target' := rfl }
  let p₂ : Path (⟨bandFun 0 (0, 0), hd h0⟩ : S) ⟨bandFun 0 (1, 0), hd h1⟩ :=
    { toFun := fun s => ⟨γ s, hd (hγ s)⟩
      continuous_toFun := γ.continuous.subtype_mk _
      source' := Subtype.ext γ.source
      target' := Subtype.ext γ.target }
  have hh : ((p₁.map F.continuous).toContinuousMap).HomotopicRel
      (p₂.map F.continuous).toContinuousMap {0, 1} :=
    (SimplyConnectedSpace.paths_homotopic p₁ p₂).map F
  have hF : ∀ s, windingMap (bandFun 0 (s, 0)) = Circle.exp (2 * Real.pi * s) := fun s => by
    have hh : ht 0 s = s := by simp [ht, lo, hi]
    rw [windingMap, if_pos (mem_range_self _)]
    exact congrArg (fun r => Circle.exp (2 * Real.pi * r)) hh
  have hz₁ : (p₁.map F.continuous).toContinuousMap 0 = Circle.exp 0 :=
    (hF 0).trans (by simp)
  have hz₂ : (p₂.map F.continuous).toContinuousMap 0 = Circle.exp 0 :=
    (windingMap_rest (detour_subset (hγ 0))).trans Circle.exp_zero.symm
  have key := Circle.isCoveringMap_exp.liftPath_apply_one_eq_of_homotopicRel hh 0 hz₁ hz₂
  rw [← (Circle.isCoveringMap_exp.eq_liftPath_iff'
      (Γ := ⟨fun s : I => 2 * Real.pi * (s : ℝ), by fun_prop⟩) hz₁).2
      ⟨funext fun s => (hF s).symm, by simp⟩,
    ← (Circle.isCoveringMap_exp.eq_liftPath_iff' (Γ := ContinuousMap.const I 0) hz₂).2
      ⟨funext fun s => Circle.exp_zero.trans (windingMap_rest (detour_subset (hγ s))).symm,
        rfl⟩] at key
  simp at key

theorem detour_subset_surface : firstBand ∪ detour ⊆ nodeTetrahedron.surface := by
  have hc : ∀ c, range (nodeTetrahedron.piece c) ⊆ nodeTetrahedron.surface := fun c =>
    (subset_iUnion (fun c => range (nodeTetrahedron.piece c)) c).trans subset_union_left
  have he : ∀ e, range (bandFun e) ⊆ nodeTetrahedron.surface := fun e x hx =>
    Or.inr (mem_iUnion.2 ⟨e, hx⟩)
  exact union_subset (he 0) (union_subset (union_subset (union_subset (hc _) (he 1)) (hc _))
    (union_subset (union_subset (hc _) (he 3)) (hc _)))

theorem surface_subset_kindSet_union_edgeSet :
    nodeTetrahedron.surface ⊆ nodeTetrahedron.kindSet .node ∪ nodeTetrahedron.edgeSet := by
  rintro x (hx | hx)
  · obtain ⟨c, hc⟩ := mem_iUnion.1 hx
    exact Or.inl (mem_iUnion.2 ⟨c, mem_iUnion.2 ⟨rfl, hc⟩⟩)
  · exact Or.inr hx

/-- The component of the tetrahedron that contains the first band. -/
def nodeComponent : nodeTetrahedron.Component :=
  ⟨connectedComponentIn nodeTetrahedron.surface (bandFun 0 (0, 0)), _,
    detour_subset_surface (Or.inl (mem_range_self _)), rfl⟩

/-- Four nodes joined by six edges: no box, but cycles; the component is no tree. -/
theorem nodeTetrahedron_component_not_isTree : ¬ nodeComponent.IsTree := fun h => by
  have hsub : firstBand ∪ detour ⊆ nodeComponent.carrier := by
    refine IsPreconnected.subset_connectedComponentIn ?_ (Or.inl (mem_range_self _))
      detour_subset_surface
    obtain ⟨_, rfl, h0⟩ := bandFun_end_mem 0 false 0
    exact ((isPathConnected_range_bandFun 0).union isPathConnected_detour
      ⟨_, mem_range_self (0, 0), Or.inl (Or.inl (Or.inl h0))⟩).isConnected.isPreconnected
  have hK : nodeComponent.carrier ⊆ nodeTetrahedron.surface :=
    connectedComponentIn_subset _ _
  exact not_simplyConnectedSpace_of_subset (fun x hx => surface_subset (hK hx.1))
    (fun x hx => by exact ⟨hsub (Or.inl hx),
      surface_subset_kindSet_union_edgeSet (hK (hsub (Or.inl hx)))⟩)
    (fun x hx => by exact ⟨hsub (Or.inr hx),
      surface_subset_kindSet_union_edgeSet (hK (hsub (Or.inr hx)))⟩) h.2

/-- Some component without a box has connected nodes and edges and is no tree: being a tree
asks for more than connectedness. -/
theorem exists_connected_component_not_isTree :
    ∃ (P : LinkPattern (modelWithCornersSelf ℝ (ℂ × ℝ)) (ℂ × ℝ)) (γ : P.Link) (G : Clasper γ)
      (K : G.Component), (∀ c ∈ K.constituents, G.kind c ≠ .box) ∧
        IsConnected (K.carrier ∩ (G.kindSet .node ∪ G.edgeSet)) ∧ ¬ K.IsTree := by
  refine ⟨_, _, nodeTetrahedron, nodeComponent,
    fun _ _ => (by decide : ConstituentKind.node ≠ .box), ?_,
    nodeTetrahedron_component_not_isTree⟩
  have hK : nodeComponent.carrier ⊆ nodeTetrahedron.surface := connectedComponentIn_subset _ _
  rw [inter_eq_left.2 (hK.trans surface_subset_kindSet_union_edgeSet)]
  exact isConnected_connectedComponentIn_iff.2 (detour_subset_surface (Or.inl (mem_range_self _)))

/-- A box-free clasper with a cycle of nodes and edges is no tree clasper. -/
theorem nodeTetrahedron_not_isTree : ¬ nodeTetrahedron.IsTree := fun h =>
  nodeTetrahedron_component_not_isTree (h.2 nodeComponent)

/-- The box condition holds for it, so it is the cycle that fails. -/
theorem nodeTetrahedron_kind_ne_box (c : nodeTetrahedron.Constituent) :
    nodeTetrahedron.kind c ≠ .box := (by decide : ConstituentKind.node ≠ .box)

end Clasper.TetrahedronExample

namespace Clasper.MixedExample

open Set unitInterval PlaneClasper Clasper.DiskBandExample
open scoped Manifold ContDiff

theorem mix_surface_eq : mixClasper.surface =
    range (mixClasper.piece (0 : Fin 2)) ∪ range bandFun ∪
      range (mixClasper.piece (1 : Fin 2)) := by
  show (⋃ c : Fin 2, range (mixClasper.piece c)) ∪ (⋃ _e : Unit, range bandFun) = _
  ext x
  simp only [mem_union, mem_iUnion, Fin.exists_fin_two, exists_const]
  tauto

theorem mix_isConnected_surface : IsConnected mixClasper.surface := by
  have hA : ∀ c, IsConnected (range (mixClasper.piece c)) := fun c => by
    have : ConnectedSpace (mixClasper.kind c).model :=
      isConnected_iff_connectedSpace.1 (ConstituentKind.isConnected_model _)
    exact isConnected_range (mixClasper.piece c).2
  have : ConnectedSpace I := isConnected_iff_connectedSpace.1 (isConnected_Icc zero_le_one)
  have hB : IsConnected (range bandFun) := isConnected_range continuous_bandFun
  obtain ⟨z₀, -, h₀⟩ := mixClasper.end_mem () false 0
  obtain ⟨z₁, -, h₁⟩ := mixClasper.end_mem () true 0
  rw [mix_surface_eq]
  have h01 : (range (mixClasper.piece (0 : Fin 2)) ∩ range bandFun).Nonempty :=
    ⟨bandFun (0, 0), ⟨z₀, h₀⟩, mem_range_self _⟩
  have h12 : ((range (mixClasper.piece (0 : Fin 2)) ∪ range bandFun) ∩
      range (mixClasper.piece (1 : Fin 2))).Nonempty :=
    ⟨bandFun (1, 0), Or.inr (mem_range_self _), ⟨z₁, h₁⟩⟩
  exact IsConnected.union h12 (IsConnected.union h01 (hA (0 : Fin 2)) hB) (hA (1 : Fin 2))

theorem mix_carrier_eq (K : mixClasper.Component) : K.carrier = mixClasper.surface := by
  obtain ⟨x, hx, hK⟩ := K.exists_eq
  rw [hK, mix_isConnected_surface.isPreconnected.connectedComponentIn hx]

/-- The one component of the clasper. -/
def mixComponent : mixClasper.Component :=
  ⟨connectedComponentIn mixClasper.surface (bandFun (0, 0)),
    bandFun (0, 0), by rw [mix_surface_eq]; exact Or.inl (Or.inr (mem_range_self _)), rfl⟩

theorem mix_mem_constituents (K : mixClasper.Component) (c : Fin 2) : c ∈ K.constituents := by
  change range (mixClasper.piece c) ⊆ K.carrier
  rw [mix_carrier_eq K, mix_surface_eq]
  fin_cases c
  · exact subset_union_left.trans subset_union_left
  · exact subset_union_right

theorem mix_nodeEdge_eq (K : mixClasper.Component) :
    K.carrier ∩ (mixClasper.kindSet .node ∪ mixClasper.edgeSet) = range bandFun := by
  have hn : mixClasper.kindSet .node = ∅ := by
    refine iUnion_eq_empty.2 fun c => iUnion_eq_empty.2 fun h => absurd h ?_
    rcases mixKind_cases c with h' | h' <;> simp [mixClasper, h']
  have he : mixClasper.edgeSet = range bandFun :=
    show (⋃ _e : Unit, range bandFun) = range bandFun from iUnion_const _
  rw [hn, he, empty_union, mix_carrier_eq K, mix_surface_eq]
  exact inter_eq_right.2 (subset_union_left.trans' subset_union_right)

/-- Each component of the disk-leaf–leaf clasper is a tree component. -/
theorem mixClasper_component_isTree (K : mixClasper.Component) : K.IsTree := by
  refine ⟨fun c _ => ?_, ?_⟩
  · rcases mixKind_cases c with h | h <;> simp [mixClasper, h]
  · rw [mix_nodeEdge_eq K]
    exact simplyConnectedSpace_range_bandFun

/-- A disk-leaf joined by an edge to a leaf is a tree clasper. -/
theorem mixClasper_isTree : mixClasper.IsTree :=
  ⟨mix_isConnected_surface, mixClasper_component_isTree⟩

/-- It is an admissible forest clasper, for its disk-leaf, and not a strict one, for its leaf. -/
theorem mixClasper_isAdmissibleForest_and_not_isStrictForest :
    (∀ K : mixClasper.Component, K.IsAdmissible) ∧ ¬ (∀ K : mixClasper.Component, K.IsStrict) :=
  ⟨fun K => ⟨mixClasper_component_isTree K, (0 : Fin 2), mix_mem_constituents K 0, rfl⟩,
    fun h => (h mixComponent).2 (1 : Fin 2) (mix_mem_constituents _ 1) rfl⟩

/-- A tree clasper with a disk-leaf and a leaf: admissible, and not a strict tree clasper. -/
theorem mixClasper_isTree_and_isAdmissibleForest_and_not_isStrictTree :
    mixClasper.IsTree ∧ (∀ K : mixClasper.Component, K.IsAdmissible) ∧ ¬ mixClasper.IsStrictTree :=
  ⟨mixClasper_isTree, mixClasper_isAdmissibleForest_and_not_isStrictForest.1,
    fun h => mixClasper_isAdmissibleForest_and_not_isStrictForest.2 h.2⟩

end Clasper.MixedExample

namespace Clasper.YClasperExample

open Set unitInterval PlaneClasper
open scoped Manifold ContDiff


def ctr : Fin 4 → ℂ := ![0, 4, -4, 4 * Complex.I]

def kindOf (c : Fin 4) : ConstituentKind := if c = 0 then .node else .diskLeaf

theorem kindOf_eq_node_iff (c : Fin 4) : kindOf c = .node ↔ c = 0 := by
  unfold kindOf
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun h' => absurd h' (by decide), fun h' => absurd h' h⟩

theorem kindOf_ne_leaf (c : Fin 4) : kindOf c ≠ .leaf := by
  unfold kindOf; split_ifs <;> decide

theorem kindOf_ne_box (c : Fin 4) : kindOf c ≠ .box := by
  unfold kindOf; split_ifs <;> decide

theorem model_kindOf (c : Fin 4) : (kindOf c).model = Metric.closedBall 0 1 := by
  unfold kindOf; split_ifs <;> rfl

def yPiece (κ : ConstituentKind) (c : Fin 4) : C(κ.model, ℂ × ℝ) :=
  ⟨fun z => (ctr c + (z : ℂ), 0), by fun_prop⟩

theorem norm_le_one (κ : ConstituentKind) (z : κ.model) : ‖(z : ℂ)‖ ≤ 1 := by
  cases κ
  · exact z.2.2
  all_goals exact mem_closedBall_zero_iff.1 z.2

theorem range_yPiece (c : Fin 4) : range (yPiece (kindOf c) c) =
    (fun z : ℂ => (ctr c + z, (0 : ℝ))) '' Metric.closedBall 0 1 := by
  ext q
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z, by rw [← model_kindOf c]; exact z.2, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨z, by rw [model_kindOf]; exact hz⟩, rfl⟩


def baseBand : EmbeddedBand 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) :=
  SmoothBandKit.ofPlaneMap (fun q => PlaneClasper.bandPlane q + ((2 : ℂ), (0 : ℝ)))
    (fun p => (contDiffAt_bandPlane p).add contDiffAt_const)
    (fun p => by rw [fderiv_add_const]; exact fderiv_bandPlane_injective p)
    (fun p q hpq => bandFun_injective (add_right_cancel
      (show PlaneClasper.bandPlane (SmoothBandKit.squareIncl p) + ((2 : ℂ), (0 : ℝ)) =
        PlaneClasper.bandPlane (SmoothBandKit.squareIncl q) + ((2 : ℂ), (0 : ℝ)) from hpq)))

theorem baseBand_apply (p : I × I) : baseBand.toFun p = bandFun p + ((2 : ℂ), (0 : ℝ)) := rfl

def armX (p : I × I) : ℝ := bandA p.2 + (p.1 : ℝ) * (4 - 2 * bandA p.2)

theorem baseBand_coords (p : I × I) : (baseBand.toFun p).1.re = armX p ∧
    (baseBand.toFun p).1.im = bandY p.2 ∧ (baseBand.toFun p).2 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [baseBand_apply, Prod.fst_add, Complex.add_re, bandFun_re, armX]
    simp only [Complex.re_ofNat]
    ring
  · rw [baseBand_apply, Prod.fst_add, Complex.add_im, bandFun_im]
    simp
  · simp [baseBand_apply, bandFun]

theorem arm_bounds (p : I × I) : bandY p.2 ^ 2 ≤ 1 / 16 ∧
    bandA p.2 ^ 2 + bandY p.2 ^ 2 = 1 ∧ 15 / 16 ≤ bandA p.2 ∧ bandA p.2 ≤ 1 ∧
    bandA p.2 ≤ armX p ∧ armX p ≤ 4 - bandA p.2 ∧ |bandY p.2| ≤ 1 / 4 := by
  have hy : bandY p.2 ^ 2 ≤ 1 / 16 := by
    have h1 := p.2.2.1; have h2 := p.2.2.2
    unfold bandY
    nlinarith
  have ha2 := bandA_sq p.2
  have ha1 := bandA_le_one p.2
  have ha0 := bandA_nonneg p.2
  have hs0 := p.1.2.1; have hs1 := p.1.2.2
  refine ⟨hy, by linarith, by nlinarith, ha1, ?_, ?_, ?_⟩
  · unfold armX; nlinarith
  · unfold armX; nlinarith
  · rw [abs_le]; constructor <;> nlinarith [sq_nonneg (bandY p.2 + 1 / 4),
      sq_nonneg (bandY p.2 - 1 / 4)]

def bandMap : Fin 3 → ℂ × ℝ → ℂ × ℝ
  | 0 => fun x => x
  | 1 => fun x => -x
  | 2 => fun x => (Complex.I * Complex.conjCLE x.1, x.2)

theorem contDiff_bandMap (e : Fin 3) : ContDiff ℝ ∞ (bandMap e) := by
  fin_cases e
  · exact contDiff_id
  · exact contDiff_neg
  · exact (contDiff_const.mul (Complex.conjCLE.contDiff.comp contDiff_fst)).prodMk contDiff_snd

theorem bandMap_bandMap (e : Fin 3) (x : ℂ × ℝ) : bandMap e (bandMap e x) = x := by
  fin_cases e
  · rfl
  · exact neg_neg x
  · refine Prod.ext ?_ rfl
    simp only [bandMap, Complex.conjCLE_apply, map_mul, Complex.conj_I, Complex.conj_conj]
    rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]

def yBand (e : Fin 3) : EmbeddedBand 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) :=
  SmoothBandKit.mapInvolution (bandMap e) (contDiff_bandMap e) (bandMap_bandMap e) baseBand

theorem yBand_apply (e : Fin 3) (p : I × I) :
    (yBand e).toFun p = bandMap e (baseBand.toFun p) := rfl

theorem yBand_coords (e : Fin 3) (p : I × I) :
    ((yBand e).toFun p).1.re = ![armX p, -armX p, bandY p.2] e ∧
    ((yBand e).toFun p).1.im = ![bandY p.2, -bandY p.2, armX p] e ∧
    ((yBand e).toFun p).2 = 0 := by
  obtain ⟨h1, h2, h3⟩ := baseBand_coords p
  rw [yBand_apply]
  fin_cases e
  · exact ⟨h1, h2, h3⟩
  · refine ⟨?_, ?_, ?_⟩ <;> simp [bandMap, h1, h2, h3]
  · refine ⟨?_, ?_, ?_⟩ <;> simp [bandMap, h1, h2, h3]

def yTarget (x : Fin 3 × Bool) : Fin 4 := if x.2 then x.1.succ else 0

theorem norm_eq_one_of (w : ℂ) (h : w.re ^ 2 + w.im ^ 2 = 1) : ‖w‖ = 1 := by
  have h0 := norm_nonneg w
  have := norm_sq_eq_re_sq_add_im_sq w
  nlinarith

theorem yEnd_mem (e : Fin 3) (b : Bool) (t : I) :
    ∃ z : (kindOf (yTarget (e, b))).model, ‖(z : ℂ)‖ = 1 ∧
      yPiece (kindOf (yTarget (e, b))) (yTarget (e, b)) z =
        (yBand e).toFun (if b then 1 else 0, t) := by
  set w := ((yBand e).toFun (if b then 1 else 0, t)).1 - ctr (yTarget (e, b)) with hw
  have hn : ‖w‖ = 1 := by
    apply norm_eq_one_of
    obtain ⟨h1, h2, -⟩ := yBand_coords e (if b then 1 else 0, t)
    obtain ⟨-, hay, -⟩ := arm_bounds (if b then 1 else 0, t)
    rw [hw, Complex.sub_re, Complex.sub_im, h1, h2]
    cases b <;> fin_cases e <;>
      simp [yTarget, ctr, armX] at hay ⊢ <;> linarith
  refine ⟨⟨w, by rw [model_kindOf]; exact mem_closedBall_zero_iff.2 hn.le⟩, hn, ?_⟩
  refine Prod.ext ?_ (yBand_coords e _).2.2.symm
  show ctr (yTarget (e, b)) + w = _
  rw [hw]
  ring

theorem fst_eq_zero_of (p : I × I) (h : armX p ^ 2 + bandY p.2 ^ 2 ≤ 1) : (p.1 : ℝ) = 0 := by
  obtain ⟨-, hay, ha, ha1, -, -, -⟩ := arm_bounds p
  have hs0 := p.1.2.1
  unfold armX at h
  have hk : (p.1 : ℝ) * (4 - 2 * bandA p.2) * (2 * bandA p.2 +
      (p.1 : ℝ) * (4 - 2 * bandA p.2)) ≤ 0 := by nlinarith
  have hpos : 0 < (4 - 2 * bandA p.2) * (2 * bandA p.2 + (p.1 : ℝ) * (4 - 2 * bandA p.2)) := by
    apply mul_pos <;> nlinarith
  nlinarith

theorem fst_eq_one_of (p : I × I) (h : (armX p - 4) ^ 2 + bandY p.2 ^ 2 ≤ 1) :
    (p.1 : ℝ) = 1 := by
  obtain ⟨-, hay, ha, ha1, -, -, -⟩ := arm_bounds p
  have hs1 := p.1.2.2
  unfold armX at h
  have hk : (1 - (p.1 : ℝ)) * (4 - 2 * bandA p.2) * (2 * bandA p.2 +
      (1 - (p.1 : ℝ)) * (4 - 2 * bandA p.2)) ≤ 0 := by nlinarith
  have hpos : 0 < (4 - 2 * bandA p.2) * (2 * bandA p.2 +
      (1 - (p.1 : ℝ)) * (4 - 2 * bandA p.2)) := by
    apply mul_pos <;> nlinarith
  nlinarith

theorem yBand_meets (e : Fin 3) (p : I × I) (c : Fin 4) (z : (kindOf c).model)
    (h : (yBand e).toFun p = yPiece (kindOf c) c z) :
    (p.1 : ℝ) = 0 ∧ yTarget (e, false) = c ∨ (p.1 : ℝ) = 1 ∧ yTarget (e, true) = c := by
  have hz := norm_le_one _ z
  have hn := norm_sq_eq_re_sq_add_im_sq (z : ℂ)
  have hz2 : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 ≤ 1 := by nlinarith [norm_nonneg (z : ℂ)]
  have hr := abs_le.1 (Complex.abs_re_le_norm (z : ℂ))
  have hi := abs_le.1 (Complex.abs_im_le_norm (z : ℂ))
  have h1 : ((yBand e).toFun p).1 = ctr c + (z : ℂ) := congrArg Prod.fst h
  have hzr : (z : ℂ).re = ((yBand e).toFun p).1.re - (ctr c).re := by
    rw [h1, Complex.add_re]; ring
  have hzi : (z : ℂ).im = ((yBand e).toFun p).1.im - (ctr c).im := by
    rw [h1, Complex.add_im]; ring
  obtain ⟨c1, c2, -⟩ := yBand_coords e p
  rw [hzr, hzi, c1, c2] at hz2
  rw [hzr, c1] at hr
  rw [hzi, c2] at hi
  obtain ⟨-, -, ha, -, hx1, hx2, hy⟩ := arm_bounds p
  have hy' := abs_le.1 hy
  fin_cases e <;> fin_cases c <;> simp [ctr] at hz2 hr hi <;>
    first
    | (exfalso; linarith)
    | exact Or.inl ⟨fst_eq_zero_of p (by nlinarith), rfl⟩
    | exact Or.inr ⟨fst_eq_one_of p (by nlinarith), rfl⟩


def yClasper : Clasper PlaneClasper.link where
  Constituent := Fin 4
  kind := kindOf
  Edge := Fin 3
  target := yTarget
  piece c := yPiece (kindOf c) c
  piece_tame c := ⟨⟨fun q => (ctr c + (q.1 : ℂ), (q.2 : ℝ) - 1 / 2), by fun_prop⟩, by
    rintro ⟨z, u⟩ ⟨z', u'⟩ h
    simp only [ContinuousMap.coe_mk, Prod.mk.injEq, add_right_inj] at h
    exact Prod.ext (Subtype.ext h.1) (Subtype.ext (by linarith [h.2])), fun z => by
    simp only [ContinuousMap.coe_mk, yPiece]
    exact Prod.ext rfl (by norm_num)⟩
  band := yBand
  piece_injective := by
    rintro ⟨c, z⟩ ⟨c', z'⟩ h
    have h1 : ctr c + (z : ℂ) = ctr c' + (z' : ℂ) := congrArg Prod.fst h
    have hre := congrArg Complex.re h1
    have him := congrArg Complex.im h1
    have a := abs_le.1 (Complex.abs_re_le_norm (z : ℂ))
    have b := abs_le.1 (Complex.abs_im_le_norm (z : ℂ))
    have a' := abs_le.1 (Complex.abs_re_le_norm (z' : ℂ))
    have b' := abs_le.1 (Complex.abs_im_le_norm (z' : ℂ))
    have hz := norm_le_one _ z
    have hz' := norm_le_one _ z'
    fin_cases c <;> fin_cases c' <;>
      first
      | exact Sigma.ext rfl (heq_of_eq (Subtype.ext (add_left_cancel h1)))
      | (simp [ctr] at hre him; linarith)
  band_injective := by
    rintro ⟨e, p⟩ ⟨e', q⟩ h
    have hre := congrArg (fun x : ℂ × ℝ => x.1.re) h
    have him := congrArg (fun x : ℂ × ℝ => x.1.im) h
    simp only at hre him
    rw [(yBand_coords e p).1, (yBand_coords e' q).1] at hre
    rw [(yBand_coords e p).2.1, (yBand_coords e' q).2.1] at him
    obtain ⟨-, -, ha, -, hx1, -, hy⟩ := arm_bounds p
    obtain ⟨-, -, ha', -, hx1', -, hy'⟩ := arm_bounds q
    have hy2 := abs_le.1 hy
    have hy2' := abs_le.1 hy'
    fin_cases e <;> fin_cases e' <;>
      first
      | exact Prod.ext rfl ((yBand _).isEmbedding.injective h)
      | (simp at hre him; linarith)
  end_mem e b t := yEnd_mem e b t
  band_meets e p c z h := by
    rcases yBand_meets e p c z h with ⟨h0, hc⟩ | ⟨h0, hc⟩
    · exact Or.inl ⟨Subtype.ext h0, hc⟩
    · exact Or.inr ⟨Subtype.ext h0, hc⟩
  mem_interior := by
    rw [ModelWithCorners.interior_eq_univ]
    exact ⟨fun _ _ => trivial, fun _ _ => trivial⟩
  disjoint_link := ⟨fun _ _ x _ => isEmptyElim x, fun _ _ x => isEmptyElim x⟩
  diskLeaf_meets _ _ :=
    ⟨Set.finite_empty.subset fun _ ⟨x, _⟩ => isEmptyElim x, fun _ x _ => isEmptyElim x⟩
  card_ends c := by
    rw [Nat.card_eq_fintype_card]
    fin_cases c <;> decide
  output c := absurd c.2 (kindOf_ne_box c.1)
  target_output c := absurd c.2 (kindOf_ne_box c.1)


theorem range_piece_zero :
    range (yClasper.piece (0 : Fin 4)) = (fun z : ℂ => (z, (0 : ℝ))) '' Metric.closedBall 0 1 := by
  show range (yPiece (kindOf 0) 0) = _
  rw [range_yPiece]
  simp [ctr]

theorem origin_mem : ((0 : ℂ), (0 : ℝ)) ∈ range (yClasper.piece (0 : Fin 4)) := by
  rw [range_piece_zero]
  exact ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩

theorem origin_mem_surface : ((0 : ℂ), (0 : ℝ)) ∈ yClasper.surface :=
  Or.inl (mem_iUnion.2 ⟨(0 : Fin 4), origin_mem⟩)

theorem isConnected_range_piece (c : Fin 4) : IsConnected (range (yClasper.piece c)) := by
  show IsConnected (range (yPiece (kindOf c) c))
  rw [range_yPiece]
  exact ((convex_closedBall (0 : ℂ) 1).isConnected
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩).image _ (Continuous.continuousOn (by fun_prop))

def arm (e : Fin 3) : Set (ℂ × ℝ) :=
  range (yClasper.piece (0 : Fin 4)) ∪ range (yBand e).toFun ∪ range (yClasper.piece e.succ)

theorem isConnected_arm (e : Fin 3) : IsConnected (arm e) := by
  have hB : IsConnected (range (yBand e).toFun) := isConnected_range (yBand e).toFun.continuous
  obtain ⟨z₀, -, h₀⟩ := yClasper.end_mem e false 0
  obtain ⟨z₁, -, h₁⟩ := yClasper.end_mem e true 0
  have h01 : (range (yClasper.piece (0 : Fin 4)) ∩ range (yBand e).toFun).Nonempty :=
    ⟨(yBand e).toFun (0, 0), ⟨z₀, h₀⟩, mem_range_self _⟩
  have h12 : ((range (yClasper.piece (0 : Fin 4)) ∪ range (yBand e).toFun) ∩
      range (yClasper.piece e.succ)).Nonempty :=
    ⟨(yBand e).toFun (1, 0), Or.inr (mem_range_self _), ⟨z₁, h₁⟩⟩
  exact IsConnected.union h12 (IsConnected.union h01 (isConnected_range_piece 0) hB)
    (isConnected_range_piece _)

theorem surface_eq : yClasper.surface = ⋃ e, arm e := by
  apply Subset.antisymm
  · rintro x (hx | hx)
    · obtain ⟨c, hc⟩ := mem_iUnion.1 hx
      fin_cases c
      · exact mem_iUnion.2 ⟨0, Or.inl (Or.inl hc)⟩
      · exact mem_iUnion.2 ⟨0, Or.inr hc⟩
      · exact mem_iUnion.2 ⟨1, Or.inr hc⟩
      · exact mem_iUnion.2 ⟨2, Or.inr hc⟩
    · obtain ⟨e, he⟩ := mem_iUnion.1 hx
      exact mem_iUnion.2 ⟨e, Or.inl (Or.inr he)⟩
  · refine iUnion_subset fun e => union_subset (union_subset ?_ ?_) ?_
    · exact (subset_iUnion (fun c => range (yClasper.piece c)) (0 : Fin 4)).trans subset_union_left
    · exact (subset_iUnion (fun e => range (yClasper.band e).toFun) e).trans subset_union_right
    · exact (subset_iUnion (fun c => range (yClasper.piece c)) e.succ).trans subset_union_left

theorem isConnected_surface : IsConnected yClasper.surface := by
  rw [surface_eq]
  refine ⟨⟨(0, 0), mem_iUnion.2 ⟨0, Or.inl (Or.inl origin_mem)⟩⟩,
    isPreconnected_iUnion ?_ fun e => (isConnected_arm e).isPreconnected⟩
  exact ⟨(0, 0), mem_iInter.2 fun _ => Or.inl (Or.inl origin_mem)⟩

theorem carrier_eq (K : yClasper.Component) : K.carrier = yClasper.surface := by
  obtain ⟨x, hx, hK⟩ := K.exists_eq
  rw [hK, isConnected_surface.isPreconnected.connectedComponentIn hx]

theorem mem_constituents (K : yClasper.Component) (c : Fin 4) : c ∈ K.constituents := by
  change range (yClasper.piece c) ⊆ K.carrier
  rw [carrier_eq K]
  exact (subset_iUnion (fun c => range (yClasper.piece c)) c).trans subset_union_left

def hub : Set (ℂ × ℝ) := range (yClasper.piece (0 : Fin 4)) ∪ ⋃ e, range (yBand e).toFun

theorem nodeEdge_eq (K : yClasper.Component) :
    K.carrier ∩ (yClasper.kindSet .node ∪ yClasper.edgeSet) = hub := by
  have hn : yClasper.kindSet .node = range (yClasper.piece (0 : Fin 4)) := by
    ext x
    simp only [Clasper.kindSet, mem_iUnion]
    constructor
    · rintro ⟨c, hc, hx⟩
      obtain rfl : c = (0 : Fin 4) := (kindOf_eq_node_iff c).1 hc
      exact hx
    · intro hx
      exact ⟨(0 : Fin 4), (kindOf_eq_node_iff 0).2 rfl, hx⟩
  have he : yClasper.edgeSet = ⋃ e, range (yBand e).toFun := rfl
  rw [hn, he, carrier_eq K]
  refine inter_eq_right.2 (union_subset ?_ subset_union_right)
  exact (subset_iUnion (fun c => range (yClasper.piece c)) (0 : Fin 4)).trans subset_union_left

theorem bandMap_smul (e : Fin 3) (b : ℝ) (x : ℂ × ℝ) : bandMap e (b • x) = b • bandMap e x := by
  fin_cases e
  · rfl
  · show -(b • x) = b • -x
    exact (smul_neg b x).symm
  · refine Prod.ext ?_ rfl
    show Complex.I * Complex.conjCLE (b • x.1) = b • (Complex.I * Complex.conjCLE x.1)
    rw [map_smul, mul_smul_comm]

theorem bandMap_disc (e : Fin 3) (z : ℂ) : ∃ w : ℂ, ‖w‖ = ‖z‖ ∧ bandMap e (z, 0) = (w, 0) := by
  fin_cases e
  · exact ⟨z, rfl, rfl⟩
  · exact ⟨-z, norm_neg z, Prod.ext rfl neg_zero⟩
  · refine ⟨Complex.I * Complex.conjCLE z, ?_, rfl⟩
    rw [norm_mul, Complex.norm_I, one_mul, Complex.conjCLE_apply, Complex.norm_conj]

theorem smul_baseBand (p : I × I) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    (∃ q, baseBand.toFun q = b • baseBand.toFun p) ∨
      ∃ z : ℂ, ‖z‖ ≤ 1 ∧ b • baseBand.toFun p = (z, 0) := by
  obtain ⟨hre, him, hsnd⟩ := baseBand_coords p
  obtain ⟨hy2, hay, ha, ha1, hx1, hx2, hy⟩ := arm_bounds p
  have hy' := abs_le.1 hy
  by_cases hc : b ^ 2 * (armX p ^ 2 + bandY p.2 ^ 2) ≤ 1
  · right
    refine ⟨b • (baseBand.toFun p).1, ?_, Prod.ext rfl (by simp [hsnd])⟩
    have hn := norm_sq_eq_re_sq_add_im_sq (b • (baseBand.toFun p).1)
    rw [Complex.smul_re, Complex.smul_im, hre, him, smul_eq_mul, smul_eq_mul] at hn
    nlinarith [norm_nonneg (b • (baseBand.toFun p).1)]
  · left
    rw [not_le] at hc
    have ht0 : 0 ≤ 1 / 2 + 2 * (b * bandY p.2) := by nlinarith
    have ht1 : 1 / 2 + 2 * (b * bandY p.2) ≤ 1 := by nlinarith
    let t' : I := ⟨1 / 2 + 2 * (b * bandY p.2), ht0, ht1⟩
    have hyt : bandY t' = b * bandY p.2 := by
      show ((1 / 2 + 2 * (b * bandY p.2)) - 1 / 2) / 2 = b * bandY p.2
      ring
    have ha'0 : 0 ≤ bandA t' := bandA_nonneg t'
    have hbX : 0 ≤ b * armX p := mul_nonneg hb0 (by linarith)
    have hlo : bandA t' ≤ b * armX p := by
      rw [bandA, hyt]
      calc √(1 - (b * bandY p.2) ^ 2) ≤ √((b * armX p) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = b * armX p := Real.sqrt_sq hbX
    have hu : 0 ≤ 1 - b := by linarith
    have hk : bandY p.2 ^ 2 ≤ bandA p.2 * (4 - bandA p.2) := by nlinarith
    have hW0 : bandA p.2 + (1 - b) * (4 - bandA p.2) ≤ 4 - b * armX p := by nlinarith
    have hW1 : 0 ≤ bandA p.2 + (1 - b) * (4 - bandA p.2) := by nlinarith
    have hsq : (bandA p.2 + (1 - b) * (4 - bandA p.2)) ^ 2 ≤ (4 - b * armX p) ^ 2 := by
      rw [sq, sq]
      exact mul_self_le_mul_self hW1 hW0
    have hW : 1 - (b * bandY p.2) ^ 2 ≤ (4 - b * armX p) ^ 2 := by
      nlinarith [mul_nonneg hu (sub_nonneg.2 hk), mul_nonneg (mul_nonneg hu hu) (sq_nonneg
        (bandY p.2)), sq_nonneg ((1 - b) * (4 - bandA p.2))]
    have hhi : bandA t' ≤ 4 - b * armX p := by
      rw [bandA, hyt]
      calc √(1 - (b * bandY p.2) ^ 2) ≤ √((4 - b * armX p) ^ 2) := Real.sqrt_le_sqrt hW
        _ = 4 - b * armX p := Real.sqrt_sq (by nlinarith)
    have ha'1 := bandA_le_one t'
    have hd : 0 < 4 - 2 * bandA t' := by linarith
    have hs0 : 0 ≤ (b * armX p - bandA t') / (4 - 2 * bandA t') := div_nonneg (by linarith) hd.le
    have hs1 : (b * armX p - bandA t') / (4 - 2 * bandA t') ≤ 1 := (div_le_one hd).2 (by linarith)
    refine ⟨(⟨_, hs0, hs1⟩, t'), ?_⟩
    obtain ⟨qre, qim, qsnd⟩ := baseBand_coords (⟨_, hs0, hs1⟩, t')
    refine Prod.ext (Complex.ext ?_ ?_) ?_
    · rw [qre, Prod.smul_fst, Complex.smul_re, hre, smul_eq_mul]
      show bandA t' + (b * armX p - bandA t') / (4 - 2 * bandA t') * (4 - 2 * bandA t') =
        b * armX p
      rw [div_mul_cancel₀ _ hd.ne']
      ring
    · rw [qim, Prod.smul_fst, Complex.smul_im, him, smul_eq_mul]
      exact hyt
    · rw [qsnd, Prod.smul_snd, hsnd, smul_zero]

theorem starConvex_hub : StarConvex ℝ (0 : ℂ × ℝ) hub := by
  intro y hy a b ha hb hab
  have hb1 : b ≤ 1 := by linarith
  rw [smul_zero, zero_add]
  rcases hy with hy | hy
  · rw [range_piece_zero] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    refine Or.inl ?_
    rw [range_piece_zero]
    refine ⟨b • z, ?_, by simp⟩
    rw [mem_closedBall_zero_iff] at hz ⊢
    rw [norm_smul, Real.norm_of_nonneg hb]
    nlinarith [norm_nonneg z]
  · obtain ⟨e, p, rfl⟩ := mem_iUnion.1 hy
    rw [yBand_apply, ← bandMap_smul]
    rcases smul_baseBand p hb hb1 with ⟨q, hq⟩ | ⟨z, hz, hq⟩
    · exact Or.inr (mem_iUnion.2 ⟨e, q, by rw [yBand_apply, hq]⟩)
    · obtain ⟨w, hw, hw'⟩ := bandMap_disc e z
      refine Or.inl ?_
      rw [range_piece_zero, hq, hw']
      exact ⟨w, mem_closedBall_zero_iff.2 (hw ▸ hz), rfl⟩

theorem simplyConnectedSpace_hub : SimplyConnectedSpace hub := by
  have : ContractibleSpace hub := starConvex_hub.contractibleSpace ⟨(0, 0), Or.inl origin_mem⟩
  infer_instance

theorem component_isStrict (K : yClasper.Component) : K.IsStrict := by
  refine ⟨⟨⟨fun c _ => kindOf_ne_box c, ?_⟩, (1 : Fin 4), mem_constituents K (1 : Fin 4),
    by decide⟩,
    fun c _ => kindOf_ne_leaf c⟩
  rw [nodeEdge_eq K]
  exact simplyConnectedSpace_hub

theorem yClasper_isStrictTree : yClasper.IsStrictTree := ⟨isConnected_surface, component_isStrict⟩

theorem yClasper_isAdmissibleForest : (∀ K : yClasper.Component, K.IsAdmissible) :=
  fun K => (component_isStrict K).1

theorem yClasper_isTree : yClasper.IsTree :=
  ⟨isConnected_surface, fun K => (component_isStrict K).1.1⟩

theorem yClasper_isStrictForest : (∀ K : yClasper.Component, K.IsStrict) := component_isStrict

theorem yClasper_isForest : (∀ K : yClasper.Component, K.IsTree) := fun K => (component_isStrict K).1.1

theorem yClasper_node_adjacent (e : Fin 3) :
    yClasper.kind (0 : Fin 4) = .node ∧ yClasper.kind e.succ = .diskLeaf ∧
      yClasper.Adjacent (0 : Fin 4) e.succ :=
  ⟨rfl, by fin_cases e <;> decide, ⟨e, Or.inl ⟨rfl, rfl⟩⟩⟩

theorem yClasper_degree : yClasper.degree = 2 := by
  show Nat.card {c : Fin 4 // kindOf c = .node} + 1 = 2
  rw [Nat.card_eq_fintype_card]
  decide

theorem yClasper_card_diskLeaf :
    Nat.card {c : yClasper.Constituent // yClasper.kind c = .diskLeaf} = 3 := by
  show Nat.card {c : Fin 4 // kindOf c = .diskLeaf} = 3
  rw [Nat.card_eq_fintype_card]
  decide

theorem yClasper_component_degree (K : yClasper.Component) : K.degree = 2 := by
  have e : {c // c ∈ K.constituents ∧ yClasper.kind c = .node} ≃
      {c // yClasper.kind c = .node} :=
    Equiv.subtypeEquivRight fun c => ⟨fun h => h.2, fun h => ⟨mem_constituents K c, h⟩⟩
  show Nat.card {c // c ∈ K.constituents ∧ yClasper.kind c = .node} + 1 = 2
  rw [Nat.card_congr e]
  exact yClasper_degree

theorem yClasper_iInf_degree : (⨅ K : yClasper.Component, (K.degree : ℕ∞)) = 2 := by
  have : Nonempty yClasper.Component := ⟨⟨_, _, origin_mem_surface, rfl⟩⟩
  simp only [yClasper_component_degree, Nat.cast_ofNat]
  exact iInf_const

theorem yClasper_not_isSimpleTree : ¬ yClasper.IsSimpleTree := by
  intro h
  obtain ⟨-, p, hp⟩ := (h.2 ⟨_, _, origin_mem_surface, rfl⟩).2 (1 : Fin 4)
    (mem_constituents _ (1 : Fin 4)) (by decide)
  obtain ⟨x, -⟩ := (hp.symm.subset (mem_singleton p)).2
  exact isEmptyElim x


def waveFun (ζ : Circle) : ℂ × ℝ := (4 * (ζ : ℂ), 2 * (ζ : ℂ).re * (ζ : ℂ).im)

def waveThick (x : Circle × I × I) : ℂ × ℝ :=
  (((4 + ((x.2.2 : ℝ) - 1 / 2) / 5 : ℝ) : ℂ) * (x.1 : ℂ),
    2 * (x.1 : ℂ).re * (x.1 : ℂ).im + ((x.2.1 : ℝ) - 1 / 2) / 5)

theorem continuous_waveThick : Continuous waveThick := by unfold waveThick; fun_prop

theorem waveThick_injective : Function.Injective waveThick := by
  rintro ⟨ζ, s, u⟩ ⟨ζ', s', u'⟩ hq
  simp only [waveThick, Prod.mk.injEq] at hq
  obtain ⟨hw, hz⟩ := hq
  have hu1 := u.2.1; have hu2 := u.2.2; have hu1' := u'.2.1; have hu2' := u'.2.2
  have hn := congrArg norm hw
  rw [norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, mul_one, mul_one, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg (by linarith),
    Real.norm_of_nonneg (by linarith)] at hn
  rw [hn] at hw
  have hr0 : ((4 + ((u' : ℝ) - 1 / 2) / 5 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
  have hζ : (ζ : ℂ) = ζ' := mul_left_cancel₀ hr0 hw
  rw [hζ] at hz
  exact Prod.ext (Circle.coe_inj.1 hζ) (Prod.ext (Subtype.ext (by linarith))
    (Subtype.ext (by linarith)))

theorem waveThick_half (ζ : Circle) :
    waveThick (ζ, ⟨1 / 2, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩) =
      waveFun ζ := by
  refine Prod.ext ?_ ?_ <;> simp [waveThick, waveFun]

def waveLink : PlaneClasper.circPattern.Link where
  toFun := ⟨fun x => waveFun (PlaneClasper.proj x), by unfold waveFun; fun_prop⟩
  toFun_boundaryPoint e := e.1.elim
  mem_interior _ _ := by rw [ModelWithCorners.interior_eq_univ]; trivial
  tame := ⟨⟨fun q => waveThick (PlaneClasper.proj q.1, q.2), continuous_waveThick.comp
      (by fun_prop)⟩,
    fun q q' hq => by
      have h' := waveThick_injective hq
      simp only [Prod.mk.injEq] at h'
      exact Prod.ext (PlaneClasper.proj_injective h'.1) h'.2,
    fun x => waveThick_half (PlaneClasper.proj x), fun e => e.1.elim⟩

theorem waveFun_coords (ζ : Circle) :
    (waveFun ζ).1.re = 4 * (ζ : ℂ).re ∧ (waveFun ζ).1.im = 4 * (ζ : ℂ).im := by
  constructor <;> simp [waveFun]

theorem node_ne_wave (z : (kindOf 0).model) (ζ : Circle) : yPiece (kindOf 0) 0 z ≠ waveFun ζ := by
  intro h
  have h1 : ctr 0 + (z : ℂ) = (waveFun ζ).1 := congrArg Prod.fst h
  have hre := congrArg Complex.re h1
  have him := congrArg Complex.im h1
  rw [(waveFun_coords ζ).1] at hre
  rw [(waveFun_coords ζ).2] at him
  simp only [ctr, Matrix.cons_val_zero, zero_add] at hre him
  have hz := norm_le_one _ z
  have hn := norm_sq_eq_re_sq_add_im_sq (z : ℂ)
  have hc := circle_re_sq_add_im_sq ζ
  have hsq : ‖(z : ℂ)‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (z : ℂ)]
  have h16 : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 16 := by
    rw [hre, him]
    linear_combination 16 * hc
  linarith

theorem band_ne_wave (e : Fin 3) (p : I × I) (ζ : Circle) : (yBand e).toFun p ≠ waveFun ζ := by
  intro h
  have hre := congrArg (fun x : ℂ × ℝ => x.1.re) h
  have him := congrArg (fun x : ℂ × ℝ => x.1.im) h
  rw [(yBand_coords e p).1, (waveFun_coords ζ).1] at hre
  rw [(yBand_coords e p).2.1, (waveFun_coords ζ).2] at him
  obtain ⟨hy2, -, ha, -, hx1, hx2, -⟩ := arm_bounds p
  have hc := circle_re_sq_add_im_sq ζ
  have hX : armX p ^ 2 ≤ 10 := by nlinarith
  fin_cases e <;> simp at hre him <;>
  · have e1 := congrArg (fun x : ℝ => x ^ 2) hre
    have e2 := congrArg (fun x : ℝ => x ^ 2) him
    nlinarith

theorem eq_zero_of_piece_eq_wave (c : Fin 4) (z : (kindOf c).model) (ζ : Circle)
    (h : yPiece (kindOf c) c z = waveFun ζ) (hc : c ≠ 0) : (z : ℂ) = 0 := by
  have hr := abs_le.1 (Complex.abs_re_le_norm (z : ℂ))
  have hi := abs_le.1 (Complex.abs_im_le_norm (z : ℂ))
  have hz := norm_le_one _ z
  have h1 : ctr c + (z : ℂ) = (waveFun ζ).1 := congrArg Prod.fst h
  have h2 : (0 : ℝ) = 2 * (ζ : ℂ).re * (ζ : ℂ).im := congrArg Prod.snd h
  have hn := circle_re_sq_add_im_sq ζ
  have hre := congrArg Complex.re h1
  have him := congrArg Complex.im h1
  rw [(waveFun_coords ζ).1, Complex.add_re] at hre
  rw [(waveFun_coords ζ).2, Complex.add_im] at him
  have hp : (ζ : ℂ).re * (ζ : ℂ).im = 0 := by linarith
  have key : ((ζ : ℂ).re = 0 ∧ ((ζ : ℂ).im = 1 ∨ (ζ : ℂ).im = -1)) ∨
      ((ζ : ℂ).im = 0 ∧ ((ζ : ℂ).re = 1 ∨ (ζ : ℂ).re = -1)) := by
    rcases mul_eq_zero.1 hp with h0 | h0
    · have h3 : ((ζ : ℂ).im - 1) * ((ζ : ℂ).im + 1) = 0 := by rw [h0] at hn; nlinarith
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exact Or.inl ⟨h0, Or.inl (by linarith)⟩
      · exact Or.inl ⟨h0, Or.inr (by linarith)⟩
    · have h3 : ((ζ : ℂ).re - 1) * ((ζ : ℂ).re + 1) = 0 := by rw [h0] at hn; nlinarith
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exact Or.inr ⟨h0, Or.inl (by linarith)⟩
      · exact Or.inr ⟨h0, Or.inr (by linarith)⟩
  fin_cases c
  · exact absurd rfl hc
  all_goals
    simp [ctr] at hre him
    rcases key with ⟨k1, k2 | k2⟩ | ⟨k1, k2 | k2⟩ <;>
      first
      | (exfalso; linarith)
      | exact Complex.ext (by simp only [Complex.zero_re]; linarith)
          (by simp only [Complex.zero_im]; linarith)

theorem ne_zero_of_kindOf {c : Fin 4} (h : kindOf c = .diskLeaf) : c ≠ 0 := by
  rintro rfl
  exact absurd h (by decide)

def zeroPt (c : Fin 4) : (kindOf c).model :=
  ⟨0, by rw [model_kindOf]; exact Metric.mem_closedBall_self zero_le_one⟩

/-- The angle of a wave point at height `s - 1 / 2` near the centre of the disc `c`. -/
def waveAngle (c : Fin 4) (s : I) : ℝ :=
  ![0, 0, Real.pi, Real.pi / 2] c + ![1, 1, 1, -1] c * (Real.arcsin ((s : ℝ) - 1 / 2) / 2)

/-- The wave near the centre of the disc `c`, parametrised by its height. -/
def waveShift (c : Fin 4) : C(I, ℂ) :=
  ⟨fun s => 4 * (Circle.exp (waveAngle c s) : ℂ) - ctr c, by
    unfold waveAngle
    fun_prop⟩

theorem waveShift_half (c : Fin 4) (hc : c ≠ 0) :
    waveShift c ⟨1 / 2, by norm_num, by norm_num⟩ = 0 := by
  fin_cases c
  · exact absurd rfl hc
  all_goals simp [waveShift, waveAngle, ctr, Circle.coe_exp, Complex.exp_pi_mul_I,
    Complex.exp_pi_div_two_mul_I]

theorem waveFun_waveAngle (c : Fin 4) (s : I) :
    waveFun (Circle.exp (waveAngle c s)) = (ctr c + waveShift c s, (s : ℝ) - 1 / 2) := by
  refine Prod.ext (by simp [waveFun, waveShift]) ?_
  have hs : Real.sin (Real.arcsin ((s : ℝ) - 1 / 2)) = (s : ℝ) - 1 / 2 :=
    Real.sin_arcsin (by linarith [s.2.1]) (by linarith [s.2.2])
  have h2 : Real.sin (2 * waveAngle c s) = (s : ℝ) - 1 / 2 := by
    fin_cases c <;>
      simp [waveAngle, mul_add, mul_div_cancel₀, Real.sin_add, Real.sin_two_pi,
        Real.cos_two_pi, (by simpa [one_div] using hs :
          Real.sin (Real.arcsin ((s : ℝ) - 2⁻¹)) = (s : ℝ) - 2⁻¹)]
  simp only [waveFun, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  rw [← h2, Real.sin_two_mul]
  ring

theorem waveShift_mem (c : Fin 4) (s : I) :
    (ctr c + waveShift c s, (s : ℝ) - 1 / 2) ∈ range waveLink.toFun :=
  ⟨Sum.inl ⟨(), Circle.exp (waveAngle c s)⟩, waveFun_waveAngle c s⟩

def waveClasper : Clasper waveLink where
  Constituent := Fin 4
  kind := kindOf
  Edge := Fin 3
  target := yTarget
  piece c := yPiece (kindOf c) c
  piece_tame := yClasper.piece_tame
  band := yBand
  piece_injective := yClasper.piece_injective
  band_injective := yClasper.band_injective
  end_mem := yClasper.end_mem
  band_meets := yClasper.band_meets
  mem_interior := yClasper.mem_interior
  disjoint_link := ⟨fun c z x hc => by
      obtain rfl : c = (0 : Fin 4) := by
        by_contra h
        exact hc (show kindOf c = .diskLeaf by simp [kindOf, h])
      exact node_ne_wave z (PlaneClasper.proj x), fun e p x => band_ne_wave e p _⟩
  diskLeaf_meets c hc := by
    have hc0 := ne_zero_of_kindOf hc
    refine ⟨(finite_singleton (zeroPt c)).subset ?_, ?_⟩
    · rintro z ⟨x, hx⟩
      exact Subtype.ext (eq_zero_of_piece_eq_wave c z _ hx hc0)
    · intro z x hx
      have hz := eq_zero_of_piece_eq_wave c z _ hx hc0
      exact ⟨by rw [hz, norm_zero]; norm_num, Clasper.DiskBandExample.exists_fibre_thickening _ (ctr c) (waveShift c)
        (waveShift_half c hc0) (waveShift_mem c) hz⟩
  card_ends := yClasper.card_ends
  output := yClasper.output
  target_output := yClasper.target_output

def wavePt : Fin 4 → Circle := ![1, 1, Circle.exp Real.pi, Circle.exp (Real.pi / 2)]

theorem waveFun_wavePt (c : Fin 4) (hc : c ≠ 0) : waveFun (wavePt c) = (ctr c, 0) := by
  fin_cases c
  · exact absurd rfl hc
  · refine Prod.ext ?_ ?_ <;> simp [waveFun, wavePt, ctr]
  · refine Prod.ext ?_ ?_ <;>
      simp [waveFun, wavePt, ctr, Circle.coe_exp, Complex.exp_pi_mul_I]
  · refine Prod.ext ?_ ?_ <;>
      simp [waveFun, wavePt, ctr, Circle.coe_exp, Complex.exp_pi_div_two_mul_I]

theorem waveClasper_inter_eq (c : Fin 4) (hc : c ≠ 0) :
    range (waveClasper.piece c) ∩ range waveLink.toFun = {(ctr c, 0)} := by
  ext q
  simp only [mem_inter_iff, mem_range, mem_singleton_iff]
  constructor
  · rintro ⟨⟨z, rfl⟩, ⟨x, hx⟩⟩
    have h0 := eq_zero_of_piece_eq_wave c z (PlaneClasper.proj x) hx.symm hc
    show (ctr c + (z : ℂ), (0 : ℝ)) = _
    rw [h0, add_zero]
  · rintro rfl
    refine ⟨⟨zeroPt c, ?_⟩, ⟨Sum.inl ⟨(), wavePt c⟩, waveFun_wavePt c hc⟩⟩
    show (ctr c + ((0 : ℂ)), (0 : ℝ)) = _
    rw [add_zero]

theorem waveClasper_isSimpleDiskLeaf (c : Fin 4) (hc : c ≠ 0) :
    waveClasper.IsSimpleDiskLeaf c :=
  ⟨show kindOf c = .diskLeaf by simp [kindOf, hc], _, waveClasper_inter_eq c hc⟩

theorem waveClasper_isSimpleTree : waveClasper.IsSimpleTree :=
  ⟨isConnected_surface, fun K => ⟨component_isStrict ⟨K.carrier, K.exists_eq⟩,
    fun c _ hc => waveClasper_isSimpleDiskLeaf c (ne_zero_of_kindOf hc)⟩⟩

theorem waveClasper_isSimpleForest : (∀ K : waveClasper.Component, K.IsSimple) := waveClasper_isSimpleTree.2

theorem waveClasper_degree : waveClasper.degree = 2 := yClasper_degree

theorem waveClasper_meets :
    range (waveClasper.piece (1 : Fin 4)) ∩ range waveLink.toFun = {((4 : ℂ), (0 : ℝ))} ∧
      range (waveClasper.piece (2 : Fin 4)) ∩ range waveLink.toFun = {((-4 : ℂ), (0 : ℝ))} ∧
      range (waveClasper.piece (3 : Fin 4)) ∩ range waveLink.toFun =
        {((4 * Complex.I : ℂ), (0 : ℝ))} :=
  ⟨waveClasper_inter_eq 1 (by decide), waveClasper_inter_eq 2 (by decide),
    waveClasper_inter_eq 3 (by decide)⟩


def mirror (x : ℂ × ℝ) : ℂ × ℝ := (x.1, 10 - x.2)

theorem contDiff_mirror : ContDiff ℝ ∞ mirror :=
  contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)

theorem mirror_mirror (x : ℂ × ℝ) : mirror (mirror x) = x :=
  Prod.ext rfl (sub_sub_cancel 10 x.2)

def lift : Bool → ℂ × ℝ → ℂ × ℝ
  | false => fun x => x
  | true => mirror

theorem lift_lift (b : Bool) (x : ℂ × ℝ) : lift b (lift b x) = x := by
  cases b
  · rfl
  · exact mirror_mirror x

theorem lift_injective (b : Bool) : Function.Injective (lift b) :=
  Function.LeftInverse.injective (lift_lift b)

theorem continuous_lift (b : Bool) : Continuous (lift b) := by
  cases b
  · exact continuous_id
  · exact contDiff_mirror.continuous

theorem continuous_lift_joint : Continuous fun q : Bool × (ℂ × ℝ) => lift q.1 q.2 :=
  continuous_prod_of_discrete_left.2 fun b => continuous_lift b

def liftHomeomorph (b : Bool) : (ℂ × ℝ) ≃ₜ (ℂ × ℝ) where
  toFun := lift b
  invFun := lift b
  left_inv := lift_lift b
  right_inv := lift_lift b
  continuous_toFun := continuous_lift b
  continuous_invFun := continuous_lift b

def hgt (b : Bool) : ℝ := if b then 10 else 0

theorem hgt_injective : Function.Injective hgt := by
  intro a b h
  cases a <;> cases b <;> first | rfl | (norm_num [hgt] at h)

theorem lift_flat (b : Bool) (x : ℂ × ℝ) (hx : x.2 = 0) : (lift b x).1 = x.1 ∧
    (lift b x).2 = hgt b := by
  cases b
  · exact ⟨rfl, hx⟩
  · exact ⟨rfl, by simp [lift, mirror, hgt, hx]⟩

theorem eq_of_lift_eq {b b' : Bool} {x x' : ℂ × ℝ} (hx : |x.2| ≤ 2) (hx' : |x'.2| ≤ 2)
    (h : lift b x = lift b' x') : b = b' ∧ x = x' := by
  have h1 := abs_le.1 hx
  have h2 := abs_le.1 hx'
  have hs := congrArg Prod.snd h
  cases b <;> cases b'
  · exact ⟨rfl, h⟩
  · simp only [lift, mirror] at hs; linarith
  · simp only [lift, mirror] at hs; linarith
  · exact ⟨rfl, lift_injective true h⟩

theorem continuous_waveFun : Continuous waveFun := by unfold waveFun; fun_prop

theorem wave_height (ζ : Circle) (s u : I) : |(waveFun ζ).2| ≤ 2 ∧
    |(waveThick (ζ, s, u)).2| ≤ 2 := by
  have hc := circle_re_sq_add_im_sq ζ
  have hs0 := s.2.1; have hs1 := s.2.2
  have k1 := sq_nonneg ((ζ : ℂ).re - (ζ : ℂ).im)
  have k2 := sq_nonneg ((ζ : ℂ).re + (ζ : ℂ).im)
  refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩ <;> simp only [waveFun, waveThick] <;>
    nlinarith

def pairPattern : LinkPattern 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) where
  circles := Bool
  arcs := Empty
  endpoint e := e.1.elim
  endpoint_injective e := e.1.elim
  endpoint_mem e := e.1.elim

def pairProj : C(pairPattern.Source, Bool × Circle) :=
  ⟨Sum.elim (fun x => (x.1, x.2)) (fun x => x.1.elim),
    continuous_sum_dom.2 ⟨continuous_sigma fun _ => continuous_const.prodMk continuous_id,
      continuous_sigma fun a => a.elim⟩⟩

theorem pairProj_injective : Function.Injective pairProj := by
  rintro (⟨b, ζ⟩ | ⟨a, _⟩) (⟨b', ζ'⟩ | ⟨a', _⟩) h
  · simp only [pairProj, ContinuousMap.coe_mk, Sum.elim_inl] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  · exact a'.elim
  · exact a.elim
  · exact a.elim

def pairLink : pairPattern.Link where
  toFun := ⟨fun x => lift (pairProj x).1 (waveFun (pairProj x).2),
    continuous_lift_joint.comp ((continuous_fst.comp pairProj.continuous).prodMk
      (continuous_waveFun.comp (continuous_snd.comp pairProj.continuous)))⟩
  toFun_boundaryPoint e := e.1.elim
  mem_interior _ _ := by rw [ModelWithCorners.interior_eq_univ]; trivial
  tame := ⟨⟨fun q => lift (pairProj q.1).1 (waveThick ((pairProj q.1).2, q.2)),
      continuous_lift_joint.comp ((continuous_fst.comp (pairProj.continuous.comp
        continuous_fst)).prodMk (continuous_waveThick.comp ((continuous_snd.comp
          (pairProj.continuous.comp continuous_fst)).prodMk continuous_snd)))⟩,
    fun q q' hq => by
      obtain ⟨hb, h'⟩ := eq_of_lift_eq (wave_height _ q.2.1 q.2.2).2
        (wave_height _ q'.2.1 q'.2.2).2 hq
      have h'' := waveThick_injective h'
      simp only [Prod.mk.injEq] at h''
      exact Prod.ext (pairProj_injective (Prod.ext hb h''.1)) (Prod.ext h''.2.1 h''.2.2),
    fun x => by
      show lift _ (waveThick (_, _)) = _
      rw [waveThick_half]
      rfl, fun e => e.1.elim⟩

def pairBand : Fin 3 × Bool → EmbeddedBand 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ)
  | (e, false) => yBand e
  | (e, true) => SmoothBandKit.mapInvolution mirror contDiff_mirror mirror_mirror (yBand e)

theorem pairBand_apply (e : Fin 3 × Bool) (p : I × I) :
    (pairBand e).toFun p = lift e.2 ((yBand e.1).toFun p) := by
  obtain ⟨e, b⟩ := e
  cases b <;> rfl

theorem abs_yBand_snd (e : Fin 3) (p : I × I) : |((yBand e).toFun p).2| ≤ 2 := by
  rw [(yBand_coords e p).2.2]; norm_num

theorem abs_yPiece_snd (c : Fin 4) (z : (kindOf c).model) :
    |(yPiece (kindOf c) c z).2| ≤ 2 := by
  show |(0 : ℝ)| ≤ 2
  norm_num

def pairPiece (c : Fin 4 × Bool) : C((kindOf c.1).model, ℂ × ℝ) :=
  ⟨fun z => lift c.2 (yPiece (kindOf c.1) c.1 z),
    (continuous_lift _).comp (ContinuousMap.continuous _)⟩

def pairWave : Clasper pairLink where
  Constituent := Fin 4 × Bool
  kind c := kindOf c.1
  Edge := Fin 3 × Bool
  target x := (yTarget (x.1.1, x.2), x.1.2)
  piece := pairPiece
  piece_tame c := by
    obtain ⟨T, hT, hcore⟩ := yClasper.piece_tame c.1
    exact ⟨⟨fun q => lift c.2 (T q), (continuous_lift _).comp T.continuous⟩,
      (lift_injective _).comp hT, fun z => congrArg (lift c.2) (hcore z)⟩
  band := pairBand
  piece_injective := by
    rintro ⟨c, z⟩ ⟨c', z'⟩ h
    obtain ⟨hb, h'⟩ := eq_of_lift_eq (b := c.2) (b' := c'.2) (abs_yPiece_snd c.1 z)
      (abs_yPiece_snd c'.1 z') h
    have hd := yClasper.piece_injective (a₁ := ⟨c.1, z⟩) (a₂ := ⟨c'.1, z'⟩) h'
    obtain ⟨c1, b1⟩ := c
    obtain ⟨c1', b1'⟩ := c'
    subst hb
    cases hd
    rfl
  band_injective := by
    rintro ⟨e, p⟩ ⟨e', q⟩ h
    have h0 : lift e.2 ((yBand e.1).toFun p) = lift e'.2 ((yBand e'.1).toFun q) := by
      rw [← pairBand_apply, ← pairBand_apply]; exact h
    obtain ⟨hb, h'⟩ := eq_of_lift_eq (abs_yBand_snd _ _) (abs_yBand_snd _ _) h0
    have hd := yClasper.band_injective (a₁ := (e.1, p)) (a₂ := (e'.1, q)) h'
    obtain ⟨h1, h2⟩ := Prod.mk.inj hd
    exact Prod.ext (Prod.ext h1 hb) h2
  end_mem e b t := by
    obtain ⟨z, hz, h⟩ := yClasper.end_mem e.1 b t
    exact ⟨z, hz, by rw [pairBand_apply]; exact congrArg (lift e.2) h⟩
  band_meets e p c z h := by
    have h0 : lift e.2 ((yBand e.1).toFun p) = lift c.2 (yPiece (kindOf c.1) c.1 z) := by
      rw [← pairBand_apply]; exact h
    obtain ⟨hb, h'⟩ := eq_of_lift_eq (abs_yBand_snd _ _) (abs_yPiece_snd c.1 z) h0
    rcases yBand_meets e.1 p c.1 z h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨Subtype.ext h1, Prod.ext h2 hb⟩
    · exact Or.inr ⟨Subtype.ext h1, Prod.ext h2 hb⟩
  mem_interior := by
    rw [ModelWithCorners.interior_eq_univ]
    exact ⟨fun _ _ => trivial, fun _ _ => trivial⟩
  disjoint_link := ⟨fun ⟨c1, b⟩ z x hc h => by
      obtain ⟨-, h'⟩ := eq_of_lift_eq (b := b) (b' := (pairProj x).1) (abs_yPiece_snd c1 z)
        (wave_height (pairProj x).2 0 0).1 h
      obtain rfl : c1 = (0 : Fin 4) := by
        by_contra h0
        exact hc (show kindOf c1 = .diskLeaf by simp [kindOf, h0])
      exact node_ne_wave z _ h',
    fun e p x h => by
      have h0 : lift e.2 ((yBand e.1).toFun p) =
          lift (pairProj x).1 (waveFun (pairProj x).2) := by
        rw [← pairBand_apply]; exact h
      obtain ⟨-, h'⟩ := eq_of_lift_eq (abs_yBand_snd _ _) (wave_height _ 0 0).1 h0
      exact band_ne_wave e.1 p _ h'⟩
  diskLeaf_meets c hc := by
    have hc0 := ne_zero_of_kindOf hc
    have key : ∀ z x, pairPiece c z = pairLink.toFun x → (z : ℂ) = 0 := fun z x h => by
      obtain ⟨-, h'⟩ := eq_of_lift_eq (b := c.2) (b' := (pairProj x).1)
        (abs_yPiece_snd c.1 z) (wave_height (pairProj x).2 0 0).1 h
      exact eq_zero_of_piece_eq_wave c.1 z _ h' hc0
    refine ⟨(finite_singleton (zeroPt c.1)).subset ?_, ?_⟩
    · rintro z ⟨x, hx⟩
      exact Subtype.ext (key z x hx)
    · intro z x hx
      have hz := key z x hx
      obtain ⟨T, hT, hTh, hTs⟩ := Clasper.DiskBandExample.exists_fibre_thickening _ (ctr c.1) (waveShift c.1)
        (waveShift_half c.1 hc0) (waveShift_mem c.1) hz
      refine ⟨by rw [hz, norm_zero]; norm_num,
        ⟨fun q => lift c.2 (T q), (continuous_lift c.2).comp T.continuous⟩,
        (lift_injective c.2).comp hT, fun w => congrArg (lift c.2) (hTh w), fun s => ?_⟩
      obtain ⟨y, hy⟩ := hTs s
      exact ⟨Sum.inl ⟨c.2, PlaneClasper.proj y⟩, congrArg (lift c.2) hy⟩
  card_ends c := by
    rw [Nat.card_eq_fintype_card]
    obtain ⟨c, b⟩ := c
    fin_cases c <;> cases b <;> decide
  output c := absurd c.2 (kindOf_ne_box c.1.1)
  target_output c := absurd c.2 (kindOf_ne_box c.1.1)

theorem surface_snd {v : ℂ × ℝ} (hv : v ∈ yClasper.surface) : v.2 = 0 := by
  rcases hv with hv | hv
  · obtain ⟨c, z, rfl⟩ := mem_iUnion.1 hv
    rfl
  · obtain ⟨e, p, rfl⟩ := mem_iUnion.1 hv
    exact (yBand_coords e p).2.2

def copySet (b : Bool) : Set (ℂ × ℝ) := lift b '' yClasper.surface

theorem snd_of_mem_copySet {b : Bool} {y : ℂ × ℝ} (hy : y ∈ copySet b) : y.2 = hgt b := by
  obtain ⟨v, hv, rfl⟩ := hy
  exact (lift_flat b v (surface_snd hv)).2

theorem lift_mem_surface (b : Bool) {v : ℂ × ℝ} (hv : v ∈ yClasper.surface) :
    lift b v ∈ pairWave.surface := by
  rcases hv with hv | hv
  · obtain ⟨c, z, rfl⟩ := mem_iUnion.1 hv
    exact Or.inl (mem_iUnion.2 ⟨(c, b), z, rfl⟩)
  · obtain ⟨e, p, rfl⟩ := mem_iUnion.1 hv
    exact Or.inr (mem_iUnion.2 ⟨(e, b), p, pairBand_apply (e, b) p⟩)

theorem mem_surface_iff {y : ℂ × ℝ} : y ∈ pairWave.surface ↔ ∃ b, y ∈ copySet b := by
  constructor
  · rintro (hy | hy)
    · obtain ⟨c, z, rfl⟩ := mem_iUnion.1 hy
      exact ⟨c.2, _, Or.inl (mem_iUnion.2 ⟨c.1, z, rfl⟩), rfl⟩
    · obtain ⟨e, p, rfl⟩ := mem_iUnion.1 hy
      exact ⟨e.2, _, Or.inr (mem_iUnion.2 ⟨e.1, p, rfl⟩), (pairBand_apply e p).symm⟩
  · rintro ⟨b, v, hv, rfl⟩
    exact lift_mem_surface b hv

theorem isConnected_copySet (b : Bool) : IsConnected (copySet b) :=
  isConnected_surface.image _ (continuous_lift b).continuousOn

theorem copySet_subset (b : Bool) : copySet b ⊆ pairWave.surface := fun _ hy =>
  mem_surface_iff.2 ⟨b, hy⟩

theorem snd_eq_of_isPreconnected {C : Set (ℂ × ℝ)} (hC : IsPreconnected C)
    (hCS : C ⊆ pairWave.surface) {x y : ℂ × ℝ} (hx : x ∈ C) (hy : y ∈ C) : x.2 = y.2 := by
  have hT : IsPreconnected (Prod.snd '' C) := hC.image _ continuous_snd.continuousOn
  have hh : ∀ w ∈ C, ∃ b, w.2 = hgt b := fun w hw => by
    obtain ⟨b, hb⟩ := mem_surface_iff.1 (hCS hw)
    exact ⟨b, snd_of_mem_copySet hb⟩
  obtain ⟨b, hb⟩ := hh x hx
  obtain ⟨b', hb'⟩ := hh y hy
  have h5 : (5 : ℝ) ∉ Prod.snd '' C := by
    rintro ⟨w, hw, h⟩
    obtain ⟨b'', hb''⟩ := hh w hw
    rw [h] at hb''
    cases b'' <;> norm_num [hgt] at hb''
  cases b <;> cases b'
  · rw [hb, hb']
  · exact absurd (hT.Icc_subset (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
      (by rw [hb, hb']; norm_num [hgt])) h5
  · exact absurd (hT.Icc_subset (mem_image_of_mem _ hy) (mem_image_of_mem _ hx)
      (by rw [hb, hb']; norm_num [hgt])) h5
  · rw [hb, hb']

theorem exists_carrier_eq (K : pairWave.Component) : ∃ b, K.carrier = copySet b := by
  obtain ⟨x, hx, hK⟩ := K.exists_eq
  obtain ⟨b, hxb⟩ := mem_surface_iff.1 hx
  refine ⟨b, ?_⟩
  rw [hK]
  apply Subset.antisymm
  · intro y hy
    obtain ⟨b', hyb'⟩ := mem_surface_iff.1 (connectedComponentIn_subset _ _ hy)
    have h := snd_eq_of_isPreconnected isPreconnected_connectedComponentIn
      (connectedComponentIn_subset _ _) (mem_connectedComponentIn hx) hy
    rw [snd_of_mem_copySet hxb, snd_of_mem_copySet hyb'] at h
    rwa [hgt_injective h]
  · exact (isConnected_copySet b).isPreconnected.subset_connectedComponentIn hxb
      (copySet_subset b)

theorem hub_subset : hub ⊆ yClasper.surface := by
  rintro v (hv | hv)
  · exact Or.inl (mem_iUnion.2 ⟨(0 : Fin 4), hv⟩)
  · exact Or.inr hv

theorem pair_nodeEdge_eq (K : pairWave.Component) {b : Bool} (hK : K.carrier = copySet b) :
    K.carrier ∩ (pairWave.kindSet .node ∪ pairWave.edgeSet) = lift b '' hub := by
  rw [hK]
  ext y
  constructor
  · rintro ⟨⟨v, hv, rfl⟩, hy⟩
    rcases hy with hy | hy
    · simp only [Clasper.kindSet, mem_iUnion] at hy
      obtain ⟨⟨c1, c2⟩, hc, z, hz⟩ := hy
      obtain ⟨-, hv'⟩ := eq_of_lift_eq (b := c2) (b' := b) (abs_yPiece_snd c1 z)
        (by rw [surface_snd hv]; norm_num) hz
      obtain rfl : c1 = (0 : Fin 4) := (kindOf_eq_node_iff c1).1 hc
      exact ⟨v, Or.inl ⟨z, hv'⟩, rfl⟩
    · obtain ⟨e, p, hp⟩ := mem_iUnion.1 hy
      have hp' : lift e.2 ((yBand e.1).toFun p) = lift b v :=
        (pairBand_apply e p).symm.trans hp
      obtain ⟨-, hv'⟩ := eq_of_lift_eq (abs_yBand_snd _ _)
        (by rw [surface_snd hv]; norm_num) hp'
      exact ⟨v, Or.inr (mem_iUnion.2 ⟨e.1, p, hv'⟩), rfl⟩
  · rintro ⟨v, hv, rfl⟩
    refine ⟨⟨v, hub_subset hv, rfl⟩, ?_⟩
    rcases hv with ⟨z, rfl⟩ | hv
    · left
      simp only [Clasper.kindSet, mem_iUnion]
      exact ⟨((0 : Fin 4), b), (kindOf_eq_node_iff 0).2 rfl, z, rfl⟩
    · obtain ⟨e, p, rfl⟩ := mem_iUnion.1 hv
      exact Or.inr (mem_iUnion.2 ⟨(e, b), p, pairBand_apply (e, b) p⟩)

theorem simplyConnectedSpace_liftHub (b : Bool) : SimplyConnectedSpace (lift b '' hub) := by
  have : ContractibleSpace hub := starConvex_hub.contractibleSpace ⟨(0, 0), Or.inl origin_mem⟩
  have : ContractibleSpace (liftHomeomorph b '' hub) :=
    ((liftHomeomorph b).image hub).symm.contractibleSpace
  exact (inferInstance : SimplyConnectedSpace (liftHomeomorph b '' hub))

theorem pairWave_inter_eq (c : Fin 4 × Bool) (hc : c.1 ≠ 0) :
    range (pairWave.piece c) ∩ range pairLink.toFun = {lift c.2 (ctr c.1, 0)} := by
  ext q
  simp only [mem_inter_iff, mem_range, mem_singleton_iff]
  constructor
  · rintro ⟨⟨z, rfl⟩, ⟨x, hx⟩⟩
    obtain ⟨-, h'⟩ := eq_of_lift_eq (b := c.2) (b' := (pairProj x).1) (abs_yPiece_snd c.1 z)
      (wave_height (pairProj x).2 0 0).1 hx.symm
    have h0 := eq_zero_of_piece_eq_wave c.1 z _ h' hc
    show lift c.2 (ctr c.1 + (z : ℂ), (0 : ℝ)) = _
    rw [h0, add_zero]
  · rintro rfl
    refine ⟨⟨zeroPt c.1, ?_⟩, ⟨Sum.inl ⟨c.2, wavePt c.1⟩, ?_⟩⟩
    · show lift c.2 (ctr c.1 + ((0 : ℂ)), (0 : ℝ)) = _
      rw [add_zero]
    · show lift c.2 (waveFun (wavePt c.1)) = _
      rw [waveFun_wavePt c.1 hc]

theorem pairWave_isSimpleDiskLeaf (c : Fin 4 × Bool) (hc : c.1 ≠ 0) :
    pairWave.IsSimpleDiskLeaf c :=
  ⟨show kindOf c.1 = .diskLeaf by simp [kindOf, hc], _, pairWave_inter_eq c hc⟩

theorem pairWave_component_isSimple (K : pairWave.Component) : K.IsSimple := by
  obtain ⟨b, hK⟩ := exists_carrier_eq K
  refine ⟨⟨⟨⟨fun c _ => kindOf_ne_box c.1, ?_⟩, ((1 : Fin 4), b), ?_,
    (by decide : kindOf 1 = .diskLeaf)⟩,
    fun c _ => kindOf_ne_leaf c.1⟩, fun c _ hc => pairWave_isSimpleDiskLeaf c
      (ne_zero_of_kindOf hc)⟩
  · rw [pair_nodeEdge_eq K hK]
    exact simplyConnectedSpace_liftHub b
  · rintro _ ⟨z, rfl⟩
    rw [hK]
    exact ⟨_, Or.inl (mem_iUnion.2 ⟨(1 : Fin 4), z, rfl⟩), rfl⟩

theorem pairWave_isSimpleForest : (∀ K : pairWave.Component, K.IsSimple) := pairWave_component_isSimple

def copyPt (b : Bool) : ℂ × ℝ := lift b ((0 : ℂ), (0 : ℝ))

theorem copyPt_mem (b : Bool) : copyPt b ∈ copySet b := ⟨_, origin_mem_surface, rfl⟩

theorem pairWave_two_components :
    ∃ K₀ K₁ : pairWave.Component, K₀.carrier ≠ K₁.carrier := by
  refine ⟨⟨_, _, copySet_subset false (copyPt_mem false), rfl⟩,
    ⟨_, _, copySet_subset true (copyPt_mem true), rfl⟩, fun h => ?_⟩
  have h' : connectedComponentIn pairWave.surface (copyPt false) =
      connectedComponentIn pairWave.surface (copyPt true) := h
  have h1 : copyPt true ∈ connectedComponentIn pairWave.surface (copyPt false) := by
    rw [h']
    exact mem_connectedComponentIn (copySet_subset true (copyPt_mem true))
  have := snd_eq_of_isPreconnected isPreconnected_connectedComponentIn
    (connectedComponentIn_subset _ _)
    (mem_connectedComponentIn (copySet_subset false (copyPt_mem false))) h1
  rw [snd_of_mem_copySet (copyPt_mem false), snd_of_mem_copySet (copyPt_mem true)] at this
  norm_num [hgt] at this

theorem pairWave_not_isTree : ¬ pairWave.IsTree := by
  intro h
  have := snd_eq_of_isPreconnected h.1.isPreconnected subset_rfl
    (copySet_subset false (copyPt_mem false)) (copySet_subset true (copyPt_mem true))
  rw [snd_of_mem_copySet (copyPt_mem false), snd_of_mem_copySet (copyPt_mem true)] at this
  norm_num [hgt] at this

theorem pairWave_component_degree (K : pairWave.Component) : K.degree = 2 := by
  obtain ⟨b, hK⟩ := exists_carrier_eq K
  have hmem : ((0 : Fin 4), b) ∈ K.constituents := by
    rintro _ ⟨z, rfl⟩
    rw [hK]
    exact ⟨_, Or.inl (mem_iUnion.2 ⟨(0 : Fin 4), z, rfl⟩), rfl⟩
  have huniq : ∀ c : {c // c ∈ K.constituents ∧ pairWave.kind c = .node},
      c.1 = ((0 : Fin 4), b) := by
    rintro ⟨⟨c1, b'⟩, hc, hk⟩
    obtain rfl : c1 = (0 : Fin 4) := (kindOf_eq_node_iff c1).1 hk
    have h1 : pairPiece ((0 : Fin 4), b') (zeroPt 0) ∈ K.carrier := hc ⟨zeroPt 0, rfl⟩
    rw [hK] at h1
    have h2 := snd_of_mem_copySet h1
    have h3 : (pairPiece ((0 : Fin 4), b') (zeroPt 0)).2 = hgt b' := (lift_flat b' _ rfl).2
    rw [h3] at h2
    exact Prod.ext rfl (hgt_injective h2)
  have : Unique {c // c ∈ K.constituents ∧ pairWave.kind c = .node} :=
    ⟨⟨⟨((0 : Fin 4), b), hmem, (kindOf_eq_node_iff 0).2 rfl⟩⟩, fun c => Subtype.ext (huniq c)⟩
  show Nat.card {c // c ∈ K.constituents ∧ pairWave.kind c = .node} + 1 = 2
  rw [Nat.card_unique]

theorem pairWave_iInf_degree : (⨅ K : pairWave.Component, (K.degree : ℕ∞)) = 2 := by
  have : Nonempty pairWave.Component :=
    ⟨⟨_, _, copySet_subset false (copyPt_mem false), rfl⟩⟩
  simp only [pairWave_component_degree, Nat.cast_ofNat]
  exact iInf_const

/-- Its disk-leaves miss the empty link, so it is no simple forest. -/
theorem yClasper_not_isSimpleForest : ¬ (∀ K : yClasper.Component, K.IsSimple) := fun h =>
  yClasper_not_isSimpleTree ⟨isConnected_surface, h⟩

/-- Two copies of the Y-shaped clasper form a strict forest. -/
theorem pairWave_isStrictForest : (∀ K : pairWave.Component, K.IsStrict) := fun K =>
  (pairWave_component_isSimple K).1

/-- A simple forest with two components is not a simple tree. -/
theorem pairWave_not_isSimpleTree : ¬ pairWave.IsSimpleTree := fun h =>
  pairWave_not_isTree ⟨h.1, fun K => (h.2 K).1.1.1⟩

/-- Nor a strict tree. -/
theorem pairWave_not_isStrictTree : ¬ pairWave.IsStrictTree := fun h =>
  pairWave_not_isTree ⟨h.1, fun K => (h.2 K).1.1⟩

end Clasper.YClasperExample

namespace Clasper.EmptyExample

open Set unitInterval PlaneClasper
open scoped Manifold ContDiff

/-- The empty clasper has no component. -/
theorem noClasper_isEmpty_component : IsEmpty noClasper.Component :=
  ⟨fun K => by
    obtain ⟨x, hx, -⟩ := K.exists_eq
    rw [noClasper_surface] at hx
    exact hx⟩

/-- The empty clasper is a forest clasper with no component (`p = 0`), and a simple one. -/
theorem noClasper_isSimpleForest : (∀ K : noClasper.Component, K.IsSimple) := fun K =>
  noClasper_isEmpty_component.elim K

/-- The empty clasper is a forest clasper with no component, and it is not a tree clasper: a tree
clasper is connected, so it is not empty. -/
theorem noClasper_isForest_and_not_isTree : (∀ K : noClasper.Component, K.IsTree) ∧ ¬ noClasper.IsTree :=
  ⟨fun K => noClasper_isEmpty_component.elim K, fun h => by
    have := h.1.nonempty
    rw [noClasper_surface] at this
    exact Set.not_nonempty_empty this⟩

end Clasper.EmptyExample

namespace Clasper

open Set
open scoped Manifold ContDiff

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓜 : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold 𝓜 ∞ M] {P : LinkPattern 𝓜 M} {γ : P.Link} {G : Clasper γ}

/-- A tree clasper is a forest clasper whose surface is connected. -/
theorem isTree_iff_isConnected_and_isForest :
    G.IsTree ↔ IsConnected G.surface ∧ (∀ K : G.Component, K.IsTree) := Iff.rfl

/-- A tree clasper has one component only: the whole surface. -/
theorem IsTree.carrier_eq (h : G.IsTree) (K : G.Component) : K.carrier = G.surface := by
  obtain ⟨x, hx, hK⟩ := K.exists_eq
  rw [hK, h.1.isPreconnected.connectedComponentIn hx]

theorem IsTree.nonempty_component (h : G.IsTree) : Nonempty G.Component := by
  obtain ⟨x, hx⟩ := h.1.nonempty
  exact ⟨⟨_, x, hx, rfl⟩⟩

theorem IsTree.mem_constituents (h : G.IsTree) (K : G.Component) (c : G.Constituent) :
    c ∈ K.constituents := by
  change range (G.piece c) ⊆ K.carrier
  rw [h.carrier_eq K]
  exact (subset_iUnion (fun c => range (G.piece c)) c).trans subset_union_left

/-- A tree clasper has no box. -/
theorem IsTree.kind_ne_box (h : G.IsTree) (c : G.Constituent) : G.kind c ≠ .box := by
  obtain ⟨K⟩ := h.nonempty_component
  exact (h.2 K).1 c (h.mem_constituents K c)

/-- In a tree clasper the nodes and the edges together form a simply connected set. -/
theorem IsTree.simplyConnectedSpace (h : G.IsTree) :
    SimplyConnectedSpace ↥(G.surface ∩ (G.kindSet .node ∪ G.edgeSet)) := by
  obtain ⟨K⟩ := h.nonempty_component
  rw [← h.carrier_eq K]
  exact (h.2 K).2

/-- A strict tree clasper is a tree clasper. -/
theorem IsStrictTree.isTree (h : G.IsStrictTree) : G.IsTree :=
  ⟨h.1, fun K => (h.2 K).1.1⟩

/-- A strict tree clasper is a strict forest clasper whose surface is connected. -/
theorem isStrictTree_iff_isTree_and_isStrictForest :
    G.IsStrictTree ↔ G.IsTree ∧ (∀ K : G.Component, K.IsStrict) :=
  ⟨fun h => ⟨h.isTree, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩

/-- A strict tree clasper has a disk-leaf. -/
theorem IsStrictTree.exists_diskLeaf (h : G.IsStrictTree) : ∃ c, G.kind c = .diskLeaf := by
  obtain ⟨K⟩ := h.isTree.nonempty_component
  obtain ⟨c, -, hc⟩ := (h.2 K).1.2
  exact ⟨c, hc⟩

/-- A strict tree clasper has no leaf. -/
theorem IsStrictTree.kind_ne_leaf (h : G.IsStrictTree) (c : G.Constituent) :
    G.kind c ≠ .leaf := by
  obtain ⟨K⟩ := h.isTree.nonempty_component
  exact (h.2 K).2 c (h.isTree.mem_constituents K c)

/-- A simple tree clasper is a strict tree clasper. -/
theorem IsSimpleTree.isStrictTree (h : G.IsSimpleTree) : G.IsStrictTree :=
  ⟨h.1, fun K => (h.2 K).1⟩

/-- A simple tree clasper is a simple forest clasper whose surface is connected. -/
theorem isSimpleTree_iff_isTree_and_isSimpleForest :
    G.IsSimpleTree ↔ G.IsTree ∧ (∀ K : G.Component, K.IsSimple) :=
  ⟨fun h => ⟨h.isStrictTree.isTree, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩

/-- Every disk-leaf of a simple tree clasper is simple: it meets the link in one point. -/
theorem IsSimpleTree.isSimpleDiskLeaf (h : G.IsSimpleTree) (c : G.Constituent)
    (hc : G.kind c = .diskLeaf) : G.IsSimpleDiskLeaf c := by
  obtain ⟨K⟩ := h.isStrictTree.isTree.nonempty_component
  exact (h.2 K).2 c (h.isStrictTree.isTree.mem_constituents K c) hc

/-- Let the clasper `G` for the link `γ` have no box, and let `G'` be a graph clasper for the image
of `γ` with the same leaves, disk-leaves, nodes and edges, as subsets of the manifold. Then `G` is
a tree clasper exactly when `G'` underlies a `Clasper.TreeClasper`, and then the two are strict
together and simple together. -/
theorem isTree_iff_exists_treeClasper {o : Manifold.Orientation 𝓜 M}
    {G' : GraphClasper o (range γ.toFun)} (hbox : ∀ c, G.kind c ≠ .box)
    (hleaf : {S | ∃ c, G.kind c = .leaf ∧ range (G.piece c) = S} = range G'.leaf)
    (hdisk : {S | ∃ c, G.kind c = .diskLeaf ∧ range (G.piece c) = S} = range G'.diskLeaf)
    (hnode : {S | ∃ c, G.kind c = .node ∧ range (G.piece c) = S} = range G'.node)
    (hedge : {S | ∃ e, range (G.band e).toFun = S} = range G'.edge) :
    (G.IsTree ↔ ∃ T : TreeClasper o (range γ.toFun), T.toGraphClasper = G') ∧
      ∀ T : TreeClasper o (range γ.toFun), T.toGraphClasper = G' →
        (G.IsStrictTree ↔ T.IsStrict) ∧ (G.IsSimpleTree ↔ T.IsSimple) := by
  have key (κ : ConstituentKind) : (range fun c : {c // G.kind c = κ} => range (G.piece c)) =
      {S | ∃ c, G.kind c = κ ∧ range (G.piece c) = S} :=
    Set.ext fun S => ⟨fun ⟨c, hc⟩ => ⟨c.1, c.2, hc⟩, fun ⟨c, hk, hc⟩ => ⟨⟨c, hk⟩, hc⟩⟩
  have h : G'.HasConstituentsOf G :=
    ⟨hbox, (key _).trans hleaf, (key _).trans hdisk, (key _).trans hnode, hedge⟩
  refine ⟨h.isTree_iff, ?_⟩
  rintro T rfl
  exact ⟨TreeClasper.isStrictTree_iff_of_hasConstituentsOf h,
    TreeClasper.isSimpleTree_iff_of_hasConstituentsOf h⟩

/-- One surface in both families, for a loop which runs once through each of the two disk-leaves of
an edge: a simple tree clasper, and a simple `Clasper.TreeClasper`. -/
theorem exists_isSimpleTree_surface_eq_carrier :
    ∃ (G : Clasper rectLink) (T : TreeClasper stdOr (range rectLink.toFun)),
      G.surface = T.carrier ∧ G.IsSimpleTree ∧ T.IsSimple := by
  obtain ⟨T, G, h, hT, hG⟩ := TreeClasper.exists_isSimpleTree_hasConstituentsOf
  exact ⟨G, T, h.surface_eq, hG, hT⟩

/-- One surface in both families, for the empty link: an edge between two disk-leaves is strict and
not simple, as a tree clasper and as a `Clasper.TreeClasper`. -/
theorem exists_isStrictTree_surface_eq_carrier :
    ∃ (G : Clasper freeLink) (T : TreeClasper stdOr (range freeLink.toFun)),
      G.surface = T.carrier ∧ G.IsStrictTree ∧ T.IsStrict ∧ ¬ G.IsSimpleTree ∧ ¬ T.IsSimple := by
  obtain ⟨T, G, h, hT, hG, hT', hG'⟩ :=
    TreeClasper.exists_isStrictTree_not_isSimpleTree_hasConstituentsOf
  exact ⟨G, T, h.surface_eq, hG, hT, hG', hT'⟩

end Clasper


namespace Clasper

open Set
open scoped Manifold ContDiff

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓜 : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold 𝓜 ∞ M] {P : LinkPattern 𝓜 M}

variable [FiniteDimensional ℝ E] [SecondCountableTopology M]
  [Fact (Module.finrank ℝ E = 3)] (o : ManifoldOrientation 𝓜 M)

/-- Surgery on the clasper without constituents changes nothing: what it yields is exactly what
is ambient isotopic to the link. -/
theorem emptyClasper_surgeryYields_iff (γ γ' : P.Link) :
    (emptyClasper γ).YieldsBySurgery o γ' ↔ γ.AmbientIsotopic γ' := by
  constructor
  · rintro ⟨V, T, hV, φ, hφ, he⟩
    exact ⟨φ, hφ, emptyClasper_result_eq o T hV ▸ he⟩
  · rintro ⟨φ, hφ, he⟩
    obtain ⟨V, T, hV⟩ := exists_emptyClasper_tameIn o γ
    exact ⟨V, T, hV, φ, hφ, (emptyClasper_result_eq o T hV).symm ▸ he⟩

/-- A link is a result of surgery on the clasper without constituents. -/
theorem emptyClasper_surgeryYields_self (γ : P.Link) : (emptyClasper γ).YieldsBySurgery o γ :=
  (emptyClasper_surgeryYields_iff o γ γ).2
    ⟨ContinuousMap.id M, ContinuousMap.HomotopicWith.refl _
      ⟨⟨Homeomorph.refl M, rfl⟩, fun _ _ => rfl⟩, rfl⟩

end Clasper

namespace Clasper.SurgeryExample

open PlaneDiskLeafClasper TwoCircleLinking
open scoped Manifold

/-- Without constituents surgery does not clasp the two split circles into the Hopf link. -/
theorem not_surgeryYields_twoLink_hopfLink [Fact (Module.finrank ℝ (ℂ × ℝ) = 3)]
    (o : ManifoldOrientation 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ)) :
    ¬ (emptyClasper twoLink).YieldsBySurgery o TwoCircleHopf.hopfLink := fun h =>
  TwoCircleHopf.hopfLink_isotopyClass_ne
    (Quot.sound ((emptyClasper_surgeryYields_iff o _ _).1 h)).symm

end Clasper.SurgeryExample

end
