import Canon.Lemmas.ComplementaryLemmas.Clasper.BoxLinking
import Canon.Lemmas.ComplementaryLemmas.Clasper.BoxReplacement
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Topology.Knot.Clasper.ClaspLinking
import Canon.Models.LinkingNumber.MeridianCurves
import Canon.Models.MirrorObstruction.AffineMirror
import Canon.Models.PlaneDiskLeafReplacement
import Canon.Models.ThickHalfPlane
import Canon.Clasper.Component.Sanity
import Canon.Topology.Knot.Clasper.Basic
import Canon.Topology.Knot.Clasper.Tree.Sanity
import Canon.Topology.ThreeManifold.ReshetikhinTuraev.Basic
import Canon.Topology.ThreeManifold.ReshetikhinTuraev.Basic.Sanity

/-!
# Tests for the exterior of the tubes of a framed link and for the gluing of surgery

The frontier of the square, the exterior of the tubes of a framed link and the gluing relation of
surgery are tested in general and on the two clasped tubes `BasicClasper.modelClasp` of the model
neighbourhood of a basic clasper.

The second part tests the four kinds of constituents of a clasper and their models: the annulus of
a leaf and the disc of a disk-leaf, of a node and of a box.

A further part tests the leaves, the edge, the neighbourhood and the associated link of a basic
clasper, surgery on it, and the replacements of a clasper by basic claspers: in general, on the
standard basic clasper of `ℂ × ℝ` and on the replacement of the I-shaped clasper with a disk-leaf
and a leaf.

The last part tests the surface of a clasper, its components with their constituents and edges,
and the adjacency of constituents: in general, against the claspers given as surfaces with numbered
pieces (`BoxedClasper`), and on five claspers of `ℂ × ℝ`: the I-shaped clasper with a disk-leaf
and a leaf, the clasper without constituents, two I-shaped claspers at two heights, the Y-shaped
clasper and the tetrahedral clasper with four boxes.
-/

noncomputable section

namespace FramedLink.SurgerySanity

open Set unitInterval

/-! ### The frontier of the square -/

/-- The frontier of the square consists of the points of `I × I` outside the open square. -/
theorem mem_squareFrontier_iff_notMem_Ioo (q : I × I) :
    q ∈ squareFrontier ↔ ¬ ((q.1 : ℝ) ∈ Ioo 0 1 ∧ (q.2 : ℝ) ∈ Ioo 0 1) := by
  constructor
  · rintro (h | h | h | h) ⟨h1, h2⟩
    · rw [h] at h1
      exact lt_irrefl _ h1.1
    · rw [h] at h1
      exact lt_irrefl _ h1.2
    · rw [h] at h2
      exact lt_irrefl _ h2.1
    · rw [h] at h2
      exact lt_irrefl _ h2.2
  · intro h
    by_contra hq
    simp only [squareFrontier, mem_ofPred_eq, not_or] at hq
    obtain ⟨a, b, c, d⟩ := hq
    exact h ⟨⟨lt_of_le_of_ne q.1.2.1 fun e => a (Subtype.ext e.symm),
      lt_of_le_of_ne q.1.2.2 fun e => b (Subtype.ext e)⟩,
      lt_of_le_of_ne q.2.2.1 fun e => c (Subtype.ext e.symm),
      lt_of_le_of_ne q.2.2.2 fun e => d (Subtype.ext e)⟩

/-- The frontier of the square is the frontier, in the plane, of the unit square `[0, 1]²`. -/
theorem mem_squareFrontier_iff_mem_frontier (q : I × I) :
    q ∈ squareFrontier ↔
      ((q.1 : ℝ), (q.2 : ℝ)) ∈ frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  rw [frontier_prod_eq, frontier_Icc zero_le_one, closure_Icc]
  simp only [mem_union, mem_prod, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro (h | h | h | h)
    · exact Or.inr ⟨Or.inl (congrArg Subtype.val h), q.2.2⟩
    · exact Or.inr ⟨Or.inr (congrArg Subtype.val h), q.2.2⟩
    · exact Or.inl ⟨q.1.2, Or.inl (congrArg Subtype.val h)⟩
    · exact Or.inl ⟨q.1.2, Or.inr (congrArg Subtype.val h)⟩
  · rintro (⟨-, h | h⟩ | ⟨h | h, -⟩)
    · exact Or.inr (Or.inr (Or.inl (Subtype.ext h)))
    · exact Or.inr (Or.inr (Or.inr (Subtype.ext h)))
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Or.inl (Subtype.ext h))

/-- The four corners of the square and the middle of its top side are on the frontier. -/
theorem corner_mem_squareFrontier :
    ((0 : I), (0 : I)) ∈ squareFrontier ∧ ((0 : I), (1 : I)) ∈ squareFrontier ∧
      ((1 : I), (0 : I)) ∈ squareFrontier ∧ ((1 : I), (1 : I)) ∈ squareFrontier ∧
        ((⟨1 / 2, by norm_num, by norm_num⟩ : I), (1 : I)) ∈ squareFrontier :=
  ⟨Or.inl rfl, Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inr rfl))⟩

/-- The centre of the square is not on the frontier. -/
theorem center_notMem_squareFrontier :
    ((⟨1 / 2, by norm_num, by norm_num⟩ : I), (⟨1 / 2, by norm_num, by norm_num⟩ : I)) ∉
      squareFrontier := by
  rw [mem_squareFrontier_iff_notMem_Ioo, not_not]
  constructor <;> constructor <;> norm_num

/-! ### The exterior of the tubes -/

section General

variable {M : Type*} [TopologicalSpace M] (L : FramedLink M)

/-- A point of a tube of a framed link is in the exterior of the tubes exactly when it is on the
frontier torus of the tube: the exterior is closed off by the frontier tori. -/
theorem toFun_mem_tubeExterior_iff (k : L.ι) (x : Circle × I × I) :
    L.toFun k x ∈ L.tubeExterior ↔ x.2 ∈ squareFrontier := by
  rw [mem_squareFrontier_iff_notMem_Ioo]
  constructor
  · intro h hx
    exact h (mem_iUnion.2 ⟨k, x, hx, rfl⟩)
  · intro hx h
    obtain ⟨k', y, hy, hxy⟩ := mem_iUnion.1 h
    have hyx : y = x := (Prod.mk.inj (L.injective (a₁ := (k', y)) (a₂ := (k, x)) hxy)).2
    exact hx (hyx ▸ hy)

/-- A point off every tube of a framed link is in the exterior of the tubes. -/
theorem mem_tubeExterior_of_notMem_range {p : M} (h : ∀ k, p ∉ range (L.toFun k)) :
    p ∈ L.tubeExterior := fun hp => by
  obtain ⟨k, y, -, hy⟩ := mem_iUnion.1 hp
  exact h k ⟨y, hy⟩

/-- The exterior of the tubes of a framed link without components is the whole space. -/
theorem tubeExterior_eq_univ [IsEmpty L.ι] : L.tubeExterior = univ :=
  eq_univ_of_forall fun _ => mem_tubeExterior_of_notMem_range L fun k => isEmptyElim k

/-- The exterior of the tubes and the tubes cover the space. -/
theorem tubeExterior_union_iUnion_range : L.tubeExterior ∪ ⋃ k, range (L.toFun k) = univ := by
  refine eq_univ_of_forall fun p => ?_
  by_cases hp : ∃ k, p ∈ range (L.toFun k)
  · exact Or.inr (mem_iUnion.2 hp)
  · exact Or.inl (mem_tubeExterior_of_notMem_range L fun k hk => hp ⟨k, hk⟩)

/-- For a framed link in `ℝ³` the exterior of the tubes is the set `FramedLink.exterior` used for
surgery on links in the 3-sphere: the two notions agree there. -/
theorem tubeExterior_eq_exterior (K : FramedLink (ℝ × ℝ × ℝ)) : K.tubeExterior = K.exterior :=
  rfl

/-! ### The gluing of surgery -/

/-- The point `(ζ, q)` of the frontier torus of the tube `k` is glued to the point `(ζ, q)` of the
new solid torus `D² × ∂(I × I)`: the longitude `ζ ↦ (ζ, q)` of the tube, a curve of the framing,
is glued to the boundary of the disc `D² × {q}`. -/
theorem surgeryGluing_toFun (k : L.ι) (ζ : Circle) (q : squareFrontier)
    (h : L.toFun k (ζ, q) ∈ L.tubeExterior) :
    L.SurgeryGluing (.inl ⟨L.toFun k (ζ, q), h⟩)
      (.inr ⟨k, ⟨ζ, mem_closedBall_zero_iff.2 (Circle.norm_coe ζ).le⟩, q⟩) :=
  ⟨k, ζ, q, h, rfl, rfl⟩

/-- A point `a` of the exterior is glued to the point `(w, q)` of the `k`-th new solid torus
exactly when `w` is on the unit circle and `a` is the point `(w, q)` of the tube `k`. -/
theorem surgeryGluing_inl_inr_iff (a : L.tubeExterior) (k : L.ι)
    (w : Metric.closedBall (0 : ℂ) 1) (q : squareFrontier) :
    L.SurgeryGluing (.inl a) (.inr ⟨k, w, q⟩) ↔
      ∃ ζ : Circle, (ζ : ℂ) = w ∧ L.toFun k (ζ, q) = a := by
  constructor
  · rintro ⟨k', ζ, q', h, ha, hb⟩
    have ha' := Sum.inl.inj ha
    have hb' := Sum.inr.inj hb
    obtain ⟨rfl, hb''⟩ := Sigma.mk.inj hb'
    have hb3 := eq_of_heq hb''
    have hw : w = ⟨ζ, mem_closedBall_zero_iff.2 (Circle.norm_coe ζ).le⟩ := (Prod.mk.inj hb3).1
    have hq : q = q' := (Prod.mk.inj hb3).2
    refine ⟨ζ, by rw [hw], ?_⟩
    rw [ha', hq]
  · rintro ⟨ζ, hw, ha⟩
    have hw' : w = ⟨ζ, mem_closedBall_zero_iff.2 (Circle.norm_coe ζ).le⟩ := Subtype.ext hw.symm
    have ha' : a = ⟨L.toFun k (ζ, q), ha ▸ a.2⟩ := Subtype.ext ha.symm
    rw [hw', ha']
    exact surgeryGluing_toFun L k ζ q _

/-- The inside of the discs of the new solid tori is glued to nothing: only the points `(w, q)`
with `‖w‖ = 1` are. -/
theorem not_surgeryGluing_of_norm_lt
    (a : L.tubeExterior ⊕ (Σ _ : L.ι, Metric.closedBall (0 : ℂ) 1 × squareFrontier)) (k : L.ι)
    (w : Metric.closedBall (0 : ℂ) 1) (q : squareFrontier) (hw : ‖(w : ℂ)‖ < 1) :
    ¬ L.SurgeryGluing a (.inr ⟨k, w, q⟩) := by
  rintro ⟨k', ζ, q', h, -, hb⟩
  obtain ⟨rfl, hb''⟩ := Sigma.mk.inj (Sum.inr.inj hb)
  have hw' : w = ⟨ζ, mem_closedBall_zero_iff.2 (Circle.norm_coe ζ).le⟩ :=
    (Prod.mk.inj (eq_of_heq hb'')).1
  rw [hw'] at hw
  simp only [Circle.norm_coe, lt_self_iff_false] at hw

/-- The gluing goes from the exterior to the new solid tori: no point of a new solid torus is
glued to anything, and no two points of the exterior are glued. -/
theorem not_surgeryGluing_inr
    (x : Σ _ : L.ι, Metric.closedBall (0 : ℂ) 1 × squareFrontier)
    (b : L.tubeExterior ⊕ (Σ _ : L.ι, Metric.closedBall (0 : ℂ) 1 × squareFrontier)) :
    ¬ L.SurgeryGluing (.inr x) b := by
  rintro ⟨k, ζ, q, h, ha, -⟩
  cases ha

/-- No two points of the exterior are glued to one another. -/
theorem not_surgeryGluing_inl_inl (a a' : L.tubeExterior) :
    ¬ L.SurgeryGluing (.inl a) (.inl a') := by
  rintro ⟨k, ζ, q, h, -, hb⟩
  cases hb

/-- A point of the exterior off every tube is glued to nothing. -/
theorem not_surgeryGluing_of_notMem_range (a : L.tubeExterior)
    (h : ∀ k, (a : M) ∉ range (L.toFun k))
    (b : L.tubeExterior ⊕ (Σ _ : L.ι, Metric.closedBall (0 : ℂ) 1 × squareFrontier)) :
    ¬ L.SurgeryGluing (.inl a) b := by
  rintro ⟨k, ζ, q, h', ha, -⟩
  exact h k ⟨(ζ, q), (congrArg Subtype.val (Sum.inl.inj ha)).symm⟩

/-- A point of the exterior is glued to at most one point. -/
theorem surgeryGluing_right_unique
    {a b b' : L.tubeExterior ⊕ (Σ _ : L.ι, Metric.closedBall (0 : ℂ) 1 × squareFrontier)}
    (h : L.SurgeryGluing a b) (h' : L.SurgeryGluing a b') : b = b' := by
  obtain ⟨k, ζ, q, hm, rfl, rfl⟩ := h
  obtain ⟨k', ζ', q', hm', ha, rfl⟩ := h'
  have e := L.injective (a₁ := (k, (ζ, (q : I × I)))) (a₂ := (k', (ζ', (q' : I × I))))
    (congrArg Subtype.val (Sum.inl.inj ha))
  obtain ⟨rfl, e2⟩ := Prod.mk.inj e
  obtain ⟨rfl, e3⟩ := Prod.mk.inj e2
  obtain rfl : q = q' := Subtype.ext e3
  rfl

/-- Every point `(ζ, q)` of the boundary torus of a new solid torus is glued to exactly one point
of the exterior: with `surgeryGluing_right_unique`, the gluing is one to one between the boundary
tori of the new solid tori and the frontier tori of the tubes. -/
theorem existsUnique_surgeryGluing (k : L.ι) (ζ : Circle) (q : squareFrontier) :
    ∃! a : L.tubeExterior, L.SurgeryGluing (.inl a)
      (.inr ⟨k, ⟨ζ, mem_closedBall_zero_iff.2 (Circle.norm_coe ζ).le⟩, q⟩) := by
  have h : L.toFun k (ζ, q) ∈ L.tubeExterior := (toFun_mem_tubeExterior_iff L k (ζ, q)).2 q.2
  refine ⟨⟨_, h⟩, surgeryGluing_toFun L k ζ q h, fun a ha => ?_⟩
  obtain ⟨ζ', hζ, ha'⟩ := (surgeryGluing_inl_inr_iff L a k _ q).1 ha
  obtain rfl : ζ' = ζ := Circle.ext hζ
  exact Subtype.ext ha'.symm

end General

/-! ### The two clasped tubes of the model of a basic clasper -/

/-- The example: the cores of the two clasped tubes of the model of a basic clasper are not in the
exterior of the tubes. -/
theorem claspMap_core_notMem_tubeExterior (i : Fin 2) (ζ : Circle) :
    BasicClasper.claspMap i (ζ, ⟨1 / 2, by norm_num, by norm_num⟩,
      ⟨1 / 2, by norm_num, by norm_num⟩) ∉ BasicClasper.modelClasp.tubeExterior := fun h =>
  center_notMem_squareFrontier ((toFun_mem_tubeExterior_iff BasicClasper.modelClasp i _).1 h)

/-- The example: a point of one of the two clasped tubes is in the exterior exactly when it is on
the frontier torus of the tube. -/
theorem claspMap_mem_tubeExterior_iff (i : Fin 2) (x : Circle × I × I) :
    BasicClasper.claspMap i x ∈ BasicClasper.modelClasp.tubeExterior ↔ x.2 ∈ squareFrontier :=
  toFun_mem_tubeExterior_iff BasicClasper.modelClasp i x

/-- The box `modelChart` of the model of a basic clasper, about the point `(4, 0)`, meets
neither of the two clasped tubes. -/
theorem modelChart_notMem_range_claspMap (p : SkeinCube) (i : Fin 2) :
    BasicClasper.modelChart p ∉ range (BasicClasper.claspMap i) := by
  rintro ⟨⟨ζ, s, u⟩, hx⟩
  have hx' : BasicClasper.claspFun i (ζ, s, u) = (BasicClasper.modelChart p : ℂ × ℝ) :=
    congrArg Subtype.val hx
  have hw := congrArg Prod.fst hx'
  simp only [BasicClasper.claspFun, BasicClasper.modelChart, ContinuousMap.coe_mk] at hw
  have hre := congrArg Complex.re hw
  have him := congrArg Complex.im hw
  simp only [Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
    add_zero, zero_add] at hre him
  have hn : (ζ : ℂ).re ^ 2 + (ζ : ℂ).im ^ 2 = 1 := by
    have := Complex.sq_norm (ζ : ℂ)
    rw [Circle.norm_coe, Complex.normSq_apply] at this
    linarith
  have hu1 := u.2.1
  have hu2 := u.2.2
  obtain ⟨⟨h1, h2, -⟩, h4, h5, -⟩ := p.2
  simp only [Prod.fst_neg, Prod.snd_neg, Prod.fst_one, Prod.snd_one] at h1 h2 h4 h5
  set r : ℝ := 5 / 2 + ((u : ℝ) - 1 / 2) / 5 with hr
  have key : r ^ 2 = (r * (ζ : ℂ).re) ^ 2 + (r * (ζ : ℂ).im) ^ 2 := by
    linear_combination (-(r ^ 2)) * hn
  have c0 : BasicClasper.center 0 = -2 := rfl
  have c1 : BasicClasper.center 1 = 2 := rfl
  fin_cases i
  · simp only [Fin.zero_eta, c0, Complex.neg_re, Complex.re_ofNat, Complex.neg_im,
      Complex.im_ofNat, neg_zero, zero_add] at hre him
    have hX : r * (ζ : ℂ).re = 6 + p.1.1 / 10 := by linarith
    rw [hX, him] at key
    nlinarith
  · simp only [Fin.mk_one, c1, Complex.re_ofNat, Complex.im_ofNat, zero_add] at hre him
    have hX : r * (ζ : ℂ).re = 2 + p.1.1 / 10 := by linarith
    rw [hX, him] at key
    nlinarith

/-- The example: the box `modelChart` of the model of a basic clasper, about the point `(4, 0)`,
lies in the exterior of the two clasped tubes. -/
theorem modelChart_mem_tubeExterior (p : SkeinCube) :
    BasicClasper.modelChart p ∈ BasicClasper.modelClasp.tubeExterior :=
  mem_tubeExterior_of_notMem_range _ (modelChart_notMem_range_claspMap p)

/-- The example: on the frontier torus of each of the two clasped tubes, the longitude through
`(ζ, q)` is glued to the boundary of the disc `D² × {q}` of the new solid torus. -/
theorem surgeryGluing_claspMap (i : Fin 2) (ζ : Circle) (q : squareFrontier)
    (h : BasicClasper.claspMap i (ζ, q) ∈ BasicClasper.modelClasp.tubeExterior) :
    BasicClasper.modelClasp.SurgeryGluing (.inl ⟨BasicClasper.claspMap i (ζ, q), h⟩)
      (.inr ⟨i, ⟨ζ, mem_closedBall_zero_iff.2 (Circle.norm_coe ζ).le⟩, q⟩) :=
  surgeryGluing_toFun BasicClasper.modelClasp i ζ q h

/-- Something that fails: a point of the box `modelChart`, which is off the two clasped tubes, is
glued to nothing by the surgery. -/
theorem not_surgeryGluing_modelChart (p : SkeinCube)
    (b : BasicClasper.modelClasp.tubeExterior ⊕
      (Σ _ : BasicClasper.modelClasp.ι, Metric.closedBall (0 : ℂ) 1 × squareFrontier)) :
    ¬ BasicClasper.modelClasp.SurgeryGluing
      (.inl ⟨BasicClasper.modelChart p, modelChart_mem_tubeExterior p⟩) b :=
  not_surgeryGluing_of_notMem_range _ ⟨_, modelChart_mem_tubeExterior p⟩
    (modelChart_notMem_range_claspMap p) b

end FramedLink.SurgerySanity

namespace Clasper.KindSanity

open Set

/-! ### The four kinds of constituents and their models -/

/-- The constituents are of exactly four kinds: leaves, disk-leaves, nodes and boxes. -/
theorem card_constituentKind : Nat.card ConstituentKind = 4 := by
  let e : ConstituentKind ≃ Fin 4 :=
    { toFun := fun k => match k with
        | .leaf => 0
        | .diskLeaf => 1
        | .node => 2
        | .box => 3
      invFun := fun i => match i with
        | 0 => .leaf
        | 1 => .diskLeaf
        | 2 => .node
        | 3 => .box
      left_inv := fun k => by cases k <;> rfl
      right_inv := fun i => by fin_cases i <;> rfl }
  rw [Nat.card_congr e, Nat.card_fin]

/-- A constituent with one end incident to it is a leaf or a disk-leaf. -/
theorem ends_eq_one_iff (k : ConstituentKind) : k.ends = 1 ↔ k = .leaf ∨ k = .diskLeaf := by
  cases k <;> simp [ConstituentKind.ends]

/-- A constituent with three ends incident to it is a node or a box. -/
theorem ends_eq_three_iff (k : ConstituentKind) : k.ends = 3 ↔ k = .node ∨ k = .box := by
  cases k <;> simp [ConstituentKind.ends]

/-- Every constituent has an odd number of ends, whatever its kind; so, each edge having two
ends, a clasper has an even number of constituents. -/
theorem odd_ends (k : ConstituentKind) : Odd k.ends := by
  cases k <;> decide

/-- Some constituents with one end are discs, the disk-leaves, which alone may meet the link, and
not every such constituent is an annulus. -/
theorem exists_oneEnded_disc : ∃ k : ConstituentKind, k.ends = 1 ∧ (0 : ℂ) ∈ k.model :=
  ⟨.diskLeaf, rfl, Metric.mem_closedBall_self zero_le_one⟩

/-- Two different kinds have the same shape, a disc with three ends: a node, whose ends play the
same part, and a box, one of whose ends is singled out. -/
theorem exists_two_threeEnded :
    ∃ k k' : ConstituentKind, k ≠ k' ∧ k.ends = 3 ∧ k'.ends = 3 ∧ k.model = k'.model :=
  ⟨.node, .box, by decide, rfl, rfl, rfl⟩

/-- A leaf is an annulus: its model is the closed unit disc without the open disc of radius `1/2`
about the centre. -/
theorem model_leaf_eq_diff :
    ConstituentKind.model .leaf = Metric.closedBall (0 : ℂ) 1 \ Metric.ball (0 : ℂ) (1 / 2) := by
  ext z
  simp only [ConstituentKind.model, mem_ofPred_eq, mem_sdiff, mem_closedBall_zero_iff,
    mem_ball_zero_iff, not_lt]
  exact and_comm

/-- The centre is missing from the model of a leaf and from no other model: a leaf is an annulus,
a disk-leaf, a node and a box are discs. -/
theorem zero_mem_model_iff (k : ConstituentKind) : (0 : ℂ) ∈ k.model ↔ k ≠ .leaf := by
  cases k
  · simp only [ConstituentKind.model, mem_ofPred_eq, norm_zero, ne_eq, not_true_eq_false,
      iff_false, not_and]
    intro h
    norm_num at h
  all_goals simp [ConstituentKind.model]

/-- The norms of the points of the model of a leaf fill the interval `[1/2, 1]`. -/
theorem norm_image_model_leaf : norm '' ConstituentKind.model .leaf = Icc (1 / 2 : ℝ) 1 := by
  ext r
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact hz
  · rintro ⟨h1, h2⟩
    refine ⟨(r : ℂ), ?_, ?_⟩
    · show 1 / 2 ≤ ‖(r : ℂ)‖ ∧ ‖(r : ℂ)‖ ≤ 1
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      exact ⟨h1, h2⟩
    · rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]

/-- The model of every kind contains the unit circle, the outer boundary circle, on which the
ends of the edges lie. -/
theorem sphere_subset_model (k : ConstituentKind) : Metric.sphere (0 : ℂ) 1 ⊆ k.model := by
  intro z hz
  rw [mem_sphere_zero_iff_norm] at hz
  cases k
  · show 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1
    rw [hz]
    norm_num
  all_goals exact mem_closedBall_zero_iff.2 hz.le

/-- The model of every kind lies in the closed unit disc. -/
theorem model_subset_closedBall (k : ConstituentKind) :
    k.model ⊆ Metric.closedBall (0 : ℂ) 1 := by
  intro z hz
  cases k
  · exact mem_closedBall_zero_iff.2 hz.2
  all_goals exact hz

/-- The models are compact: a clasper is a compact surface. -/
theorem isCompact_model (k : ConstituentKind) : IsCompact k.model := by
  cases k
  · rw [model_leaf_eq_diff]
    exact (isCompact_closedBall (0 : ℂ) 1).diff Metric.isOpen_ball
  all_goals exact isCompact_closedBall (0 : ℂ) 1

/-- The models are connected: a constituent is one connected component of the surface `A`. -/
theorem isConnected_model (k : ConstituentKind) : IsConnected k.model :=
  ConstituentKind.isConnected_model k

/-- A disc is convex and an annulus is not: the model of a kind is convex exactly when the kind
is not a leaf. -/
theorem convex_model_iff (k : ConstituentKind) : Convex ℝ k.model ↔ k ≠ .leaf := by
  cases k
  · simp only [ne_eq, not_true_eq_false, iff_false]
    intro h
    have h1 : (1 : ℂ) ∈ ConstituentKind.model .leaf := sphere_subset_model _ (by simp)
    have h2 : (-1 : ℂ) ∈ ConstituentKind.model .leaf := sphere_subset_model _ (by simp)
    have h0 := h h1 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    have e : (1 / 2 : ℝ) • (1 : ℂ) + (1 / 2 : ℝ) • (-1 : ℂ) = 0 := by
      simp
    rw [e] at h0
    exact (zero_mem_model_iff .leaf).1 h0 rfl
  all_goals simpa [ConstituentKind.model] using convex_closedBall (0 : ℂ) 1

/-- The frontier of the model of a leaf consists of two circles, that of the model of a disk-leaf,
of a node and of a box of one. -/
theorem frontier_model (k : ConstituentKind) :
    frontier k.model = if k = .leaf then Metric.sphere (0 : ℂ) (1 / 2) ∪ Metric.sphere (0 : ℂ) 1
      else Metric.sphere (0 : ℂ) 1 := by
  cases k
  · rw [if_pos rfl, model_leaf_eq_diff]
    have hcl : IsClosed (Metric.closedBall (0 : ℂ) 1 \ Metric.ball (0 : ℂ) (1 / 2)) :=
      Metric.isClosed_closedBall.sdiff Metric.isOpen_ball
    have hint : interior (Metric.closedBall (0 : ℂ) 1 \ Metric.ball (0 : ℂ) (1 / 2)) =
        Metric.ball (0 : ℂ) 1 \ Metric.closedBall (0 : ℂ) (1 / 2) := by
      rw [sdiff_eq, interior_inter, interior_closedBall _ one_ne_zero, interior_compl,
        closure_ball _ (by norm_num : (1 / 2 : ℝ) ≠ 0), ← sdiff_eq]
    rw [frontier, hcl.closure_eq, hint]
    ext z
    simp only [mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, dist_zero_right, not_lt,
      not_and, not_le, mem_union, mem_sphere_iff_norm, sub_zero]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      by_cases h : ‖z‖ < 1
      · exact Or.inl (le_antisymm (h3 h) h2)
      · exact Or.inr (le_antisymm h1 (not_lt.1 h))
    · rintro (h | h)
      · rw [h]
        norm_num
      · rw [h]
        norm_num
  all_goals
    rw [if_neg (by simp)]
    exact frontier_closedBall _ one_ne_zero

end Clasper.KindSanity

namespace Clasper.SurfaceSanity

open Set unitInterval PlaneClasper Topology
open scoped Manifold ContDiff

section General

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓜 : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold 𝓜 ∞ M] {P : LinkPattern 𝓜 M} {γ : P.Link} (G : Clasper γ)

/-! ### The surface of a clasper -/

/-- A constituent is a connected subset of the surface. -/
theorem isConnected_range_piece (c : G.Constituent) : IsConnected (range (G.piece c)) := by
  have : ConnectedSpace (G.kind c).model :=
    isConnected_iff_connectedSpace.1 (ConstituentKind.isConnected_model _)
  exact isConnected_range (G.piece c).continuous

/-- An edge is a connected subset of the surface. -/
theorem isConnected_range_band (e : G.Edge) : IsConnected (range (G.band e).toFun) := by
  have : ConnectedSpace I := isConnected_iff_connectedSpace.1 (isConnected_Icc zero_le_one)
  exact isConnected_range (G.band e).toFun.continuous

/-- Every constituent lies in the surface. -/
theorem range_piece_subset_surface (c : G.Constituent) : range (G.piece c) ⊆ G.surface :=
  fun _ hx => Or.inl (mem_iUnion.2 ⟨c, hx⟩)

/-- Every edge lies in the surface. -/
theorem range_band_subset_surface (e : G.Edge) : range (G.band e).toFun ⊆ G.surface :=
  fun _ hx => Or.inr (mem_iUnion.2 ⟨e, hx⟩)

/-- The surface of a clasper is compact. -/
theorem isCompact_surface : IsCompact G.surface := by
  refine IsCompact.union (isCompact_iUnion fun c => ?_) (isCompact_iUnion fun e => ?_)
  · have : CompactSpace (G.kind c).model :=
      isCompact_iff_compactSpace.1 (KindSanity.isCompact_model _)
    exact isCompact_range (G.piece c).continuous
  · exact isCompact_range (G.band e).toFun.continuous

/-- The surface of a clasper lies in the interior of the manifold. -/
theorem surface_subset_interior : G.surface ⊆ 𝓜.interior M := by
  rintro x (hx | hx)
  · obtain ⟨c, z, rfl⟩ := mem_iUnion.1 hx
    exact G.mem_interior.1 c z
  · obtain ⟨e, p, rfl⟩ := mem_iUnion.1 hx
    exact G.mem_interior.2 e p

/-- The surface of a clasper without disk-leaves misses the link: only disk-leaves may meet it. -/
theorem disjoint_surface_link (h : ∀ c, G.kind c ≠ .diskLeaf) :
    Disjoint G.surface (range γ.toFun) := by
  rw [Set.disjoint_left]
  rintro x (hx | hx) ⟨y, hy⟩
  · obtain ⟨c, z, rfl⟩ := mem_iUnion.1 hx
    exact G.disjoint_link.1 c z y (h c) hy.symm
  · obtain ⟨e, p, rfl⟩ := mem_iUnion.1 hx
    exact G.disjoint_link.2 e p y hy.symm

/-! ### The components of a clasper -/

/-- A component lies in the surface. -/
theorem Component.carrier_subset (K : G.Component) : K.carrier ⊆ G.surface := by
  obtain ⟨x, -, hK⟩ := K.exists_eq
  rw [hK]
  exact connectedComponentIn_subset _ _

/-- A component is connected, so it is not empty. -/
theorem Component.isConnected (K : G.Component) : IsConnected K.carrier := by
  obtain ⟨x, hx, hK⟩ := K.exists_eq
  rw [hK]
  exact isConnected_connectedComponentIn_iff.2 hx

/-- A component is the connected component in the surface of each of its points. -/
theorem Component.eq_connectedComponentIn (K : G.Component) {y : M} (hy : y ∈ K.carrier) :
    K.carrier = connectedComponentIn G.surface y := by
  obtain ⟨x, hx, hK⟩ := K.exists_eq
  rw [hK] at hy ⊢
  exact connectedComponentIn_eq hy

/-- Two components with a common point are equal. -/
theorem Component.eq_of_mem {K K' : G.Component} {y : M} (hy : y ∈ K.carrier)
    (hy' : y ∈ K'.carrier) : K = K' := by
  have h : K.carrier = K'.carrier := by
    rw [Component.eq_connectedComponentIn G K hy, Component.eq_connectedComponentIn G K' hy']
  cases K
  cases K'
  cases h
  rfl

/-- Every point of the surface lies in exactly one component. -/
theorem existsUnique_component_mem {x : M} (hx : x ∈ G.surface) :
    ∃! K : G.Component, x ∈ K.carrier :=
  ⟨⟨connectedComponentIn G.surface x, x, hx, rfl⟩, mem_connectedComponentIn hx,
    fun _ hK => Component.eq_of_mem G hK (mem_connectedComponentIn hx)⟩

/-- A constituent that meets a component is a constituent of it. -/
theorem Component.mem_constituents_of_inter (K : G.Component) {c : G.Constituent}
    (h : (range (G.piece c) ∩ K.carrier).Nonempty) : c ∈ K.constituents := by
  obtain ⟨y, hyc, hyK⟩ := h
  show range (G.piece c) ⊆ K.carrier
  rw [Component.eq_connectedComponentIn G K hyK]
  exact (isConnected_range_piece G c).isPreconnected.subset_connectedComponentIn hyc
    (range_piece_subset_surface G c)

/-- An edge that meets a component is an edge of it. -/
theorem Component.mem_edges_of_inter (K : G.Component) {e : G.Edge}
    (h : (range (G.band e).toFun ∩ K.carrier).Nonempty) : e ∈ K.edges := by
  obtain ⟨y, hye, hyK⟩ := h
  show range (G.band e).toFun ⊆ K.carrier
  rw [Component.eq_connectedComponentIn G K hyK]
  exact (isConnected_range_band G e).isPreconnected.subset_connectedComponentIn hye
    (range_band_subset_surface G e)

/-- Every constituent belongs to exactly one component. -/
theorem existsUnique_component_constituent (c : G.Constituent) :
    ∃! K : G.Component, c ∈ K.constituents := by
  obtain ⟨K, hK⟩ := exists_component_mem_constituents G c
  obtain ⟨y, hy⟩ := (isConnected_range_piece G c).nonempty
  exact ⟨K, hK, fun K' hK' => Component.eq_of_mem G (hK' hy) (hK hy)⟩

/-- Every edge belongs to exactly one component. -/
theorem existsUnique_component_edge (e : G.Edge) : ∃! K : G.Component, e ∈ K.edges := by
  obtain ⟨y, hy⟩ := (isConnected_range_band G e).nonempty
  obtain ⟨K, hK, -⟩ := existsUnique_component_mem G (range_band_subset_surface G e hy)
  have he : e ∈ K.edges := Component.mem_edges_of_inter G K ⟨y, hy, hK⟩
  exact ⟨K, he, fun K' hK' => Component.eq_of_mem G (hK' hy) (he hy)⟩

/-- An edge belongs to a component exactly when the constituent at either of its ends does: the
decomposition of a component is that of the clasper, restricted. -/
theorem Component.target_mem_constituents_iff (K : G.Component) (e : G.Edge) (b : Bool) :
    G.target (e, b) ∈ K.constituents ↔ e ∈ K.edges := by
  obtain ⟨z, -, hz⟩ := G.end_mem e b 0
  constructor
  · intro h
    exact Component.mem_edges_of_inter G K ⟨_, mem_range_self _, hz ▸ h (mem_range_self z)⟩
  · intro h
    exact Component.mem_constituents_of_inter G K ⟨_, mem_range_self z, hz ▸ h (mem_range_self _)⟩

/-- A component is the union of its constituents and its edges. -/
theorem Component.carrier_eq_union (K : G.Component) :
    K.carrier = (⋃ c ∈ K.constituents, range (G.piece c)) ∪
      ⋃ e ∈ K.edges, range (G.band e).toFun := by
  apply Subset.antisymm
  · intro x hx
    rcases Component.carrier_subset G K hx with h | h
    · obtain ⟨c, hc⟩ := mem_iUnion.1 h
      exact Or.inl (mem_iUnion₂.2 ⟨c, Component.mem_constituents_of_inter G K ⟨x, hc, hx⟩, hc⟩)
    · obtain ⟨e, he⟩ := mem_iUnion.1 h
      exact Or.inr (mem_iUnion₂.2 ⟨e, Component.mem_edges_of_inter G K ⟨x, he, hx⟩, he⟩)
  · rintro x (h | h)
    · obtain ⟨c, hc, hx⟩ := mem_iUnion₂.1 h
      exact hc hx
    · obtain ⟨e, he, hx⟩ := mem_iUnion₂.1 h
      exact he hx

/-! ### Adjacent constituents -/

/-- An edge connects `P` and `Q` exactly when it connects `Q` and `P`. -/
theorem connectedBy_comm (e : G.Edge) (P Q : G.Constituent) :
    G.ConnectedBy e P Q ↔ G.ConnectedBy e Q P :=
  ⟨fun h => h.symm, fun h => h.symm⟩

/-- `P` is adjacent to `Q` exactly when `Q` is adjacent to `P`. -/
theorem adjacent_comm (P Q : G.Constituent) : G.Adjacent P Q ↔ G.Adjacent Q P :=
  ⟨fun ⟨e, h⟩ => ⟨e, h.symm⟩, fun ⟨e, h⟩ => ⟨e, h.symm⟩⟩

/-- Every edge connects the constituents at its two ends, which are adjacent. -/
theorem connectedBy_target (e : G.Edge) :
    G.ConnectedBy e (G.target (e, false)) (G.target (e, true)) ∧
      G.Adjacent (G.target (e, false)) (G.target (e, true)) :=
  ⟨Or.inl ⟨rfl, rfl⟩, e, Or.inl ⟨rfl, rfl⟩⟩

/-- An edge connects `P` and `Q` exactly when `P` and `Q` are the constituents at its two
ends. -/
theorem connectedBy_iff_pair (e : G.Edge) (P Q : G.Constituent) :
    G.ConnectedBy e P Q ↔
      ({G.target (e, false), G.target (e, true)} : Set G.Constituent) = {P, Q} := by
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact pair_comm _ _
  · intro h
    have h1 : G.target (e, false) ∈ ({P, Q} : Set G.Constituent) := h ▸ mem_insert _ _
    have h2 : G.target (e, true) ∈ ({P, Q} : Set G.Constituent) :=
      h ▸ mem_insert_of_mem _ rfl
    have h3 : P ∈ ({G.target (e, false), G.target (e, true)} : Set G.Constituent) :=
      h.symm ▸ mem_insert _ _
    have h4 : Q ∈ ({G.target (e, false), G.target (e, true)} : Set G.Constituent) :=
      h.symm ▸ mem_insert_of_mem _ rfl
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · rcases h4 with h4 | h4
      · exact Or.inr ⟨h4.symm, h2⟩
      · exact Or.inl ⟨h1, h4.symm⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · rcases h3 with h3 | h3
      · exact Or.inl ⟨h3.symm, h2⟩
      · exact Or.inr ⟨h1, h3.symm⟩

/-- An edge connects two different constituents exactly when it is incident to both: its band
meets both. -/
theorem connectedBy_iff_inter (e : G.Edge) {P Q : G.Constituent} (h : P ≠ Q) :
    G.ConnectedBy e P Q ↔ (range (G.band e).toFun ∩ range (G.piece P)).Nonempty ∧
      (range (G.band e).toFun ∩ range (G.piece Q)).Nonempty :=
  Clasper.connectedBy_iff_inter G e h

/-- A constituent is adjacent to itself only through an edge with both ends on it. -/
theorem adjacent_self_iff (P : G.Constituent) :
    G.Adjacent P P ↔ ∃ e, G.target (e, false) = P ∧ G.target (e, true) = P :=
  ⟨fun ⟨e, h⟩ => ⟨e, h.elim id id⟩, fun ⟨e, h⟩ => ⟨e, Or.inl h⟩⟩

/-- Adjacent constituents belong to the same components. -/
theorem Adjacent.mem_constituents_iff {P Q : G.Constituent} (h : G.Adjacent P Q)
    (K : G.Component) : P ∈ K.constituents ↔ Q ∈ K.constituents := by
  obtain ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · rw [Component.target_mem_constituents_iff, Component.target_mem_constituents_iff]
  · rw [Component.target_mem_constituents_iff, Component.target_mem_constituents_iff]

end General

section Link

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓜 : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold 𝓜 1 M] [IsManifold 𝓜 ∞ M] {o : Manifold.Orientation 𝓜 M} {P : LinkPattern 𝓜 M}
  {γ : P.Link} (G : Clasper γ)

/-! ### Link with the claspers given as surfaces with numbered pieces -/

/-- Link with `Clasper.BoxedClasper.Component`: when a clasper given as a surface with numbered
pieces has the same surface, the components have the same underlying sets. -/
theorem exists_component_carrier_eq_iff_boxedClasper (B : BoxedClasper o (range γ.toFun))
    (h : B.carrier = G.surface) (s : Set M) :
    (∃ K : B.Component, K.carrier = s) ↔ ∃ K' : G.Component, K'.carrier = s :=
  BoxedClasper.exists_component_carrier_eq_iff_clasper G B h s

/-- Link with the constituents and the edges of `Clasper.BoxedClasper.Component`: for components
with the same underlying set, a constituent or an edge that is the same set in both claspers
belongs to the one component exactly when it belongs to the other. -/
theorem Component.mem_iff_boxedClasper {B : BoxedClasper o (range γ.toFun)} (K : B.Component)
    (K' : G.Component) (hK : K.carrier = K'.carrier) :
    (∀ c c', B.constituent c = range (G.piece c') →
        (c ∈ K.constituents ↔ c' ∈ K'.constituents)) ∧
      ∀ e e', B.edge e = range (G.band e').toFun → (e ∈ K.edges ↔ e' ∈ K'.edges) :=
  BoxedClasper.Component.mem_iff_clasper K K' hK

/-- Link with `Clasper.BoxedClasper.ConnectedBy`: an edge and two different constituents that
are the same sets in both claspers are connected in the one exactly when they are in the
other. -/
theorem connectedBy_iff_boxedClasper (e' : G.Edge) {c c' : G.Constituent} (hne : c ≠ c')
    (B : BoxedClasper o (range γ.toFun)) (e : Fin B.numEdges)
    (P Q : Fin B.numLeaves ⊕ Fin B.numDiskLeaves ⊕ Fin B.numNodes)
    (he : B.edge e = range (G.band e').toFun) (hP : B.constituent P = range (G.piece c))
    (hQ : B.constituent Q = range (G.piece c')) :
    B.ConnectedBy e P Q ↔ G.ConnectedBy e' c c' :=
  BoxedClasper.connectedBy_iff_clasper G e' hne B e P Q he hP hQ

/-- Link with `Clasper.BoxedClasper.Adjacent`: when the edges of the two claspers are the same
sets, two different constituents that are the same sets in both are adjacent in the one exactly
when they are in the other. -/
theorem adjacent_iff_boxedClasper {c c' : G.Constituent} (hne : c ≠ c')
    (B : BoxedClasper o (range γ.toFun))
    (P Q : Fin B.numLeaves ⊕ Fin B.numDiskLeaves ⊕ Fin B.numNodes)
    (hE : ∀ e, ∃ e', B.edge e = range (G.band e').toFun)
    (hE' : ∀ e', ∃ e, B.edge e = range (G.band e').toFun)
    (hP : B.constituent P = range (G.piece c)) (hQ : B.constituent Q = range (G.piece c')) :
    B.Adjacent P Q ↔ G.Adjacent c c' := by
  constructor
  · rintro ⟨e, h⟩
    obtain ⟨e', he⟩ := hE e
    exact ⟨e', (connectedBy_iff_boxedClasper G e' hne B e P Q he hP hQ).1 h⟩
  · rintro ⟨e', h⟩
    obtain ⟨e, he⟩ := hE' e'
    exact ⟨e, (connectedBy_iff_boxedClasper G e' hne B e P Q he hP hQ).2 h⟩

/-! ### A disk-leaf is crossed, not touched -/

/-- A flat thickened disc cannot have a fibre over an inner point on one side of its plane. -/
theorem exists_snd_neg_of_thickening {S : Set ℂ} (hS : S = Metric.closedBall 0 1) (a : ℂ)
    (T : C(S × I, ℂ × ℝ)) (hT : Function.Injective T)
    (hTh : ∀ w : S, T (w, ⟨1 / 2, by norm_num, by norm_num⟩) = (a + (w : ℂ), 0)) {z : S}
    (hz : ‖(z : ℂ)‖ < 1) : ∃ s, (T (z, s)).2 < 0 := by
  subst hS
  by_contra! hpos
  let ρ : C(ℂ, Metric.closedBall (0 : ℂ) 1) := ⟨fun w => ⟨(max 1 ‖w‖)⁻¹ • w, by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_eq_abs,
      abs_of_pos (lt_max_of_lt_left one_pos), inv_mul_le_iff₀ (lt_max_of_lt_left one_pos),
      mul_one]
    exact le_max_right _ _⟩, by
    refine Continuous.subtype_mk (((continuous_const.max continuous_norm).inv₀ fun w => ?_).smul
      continuous_id) _
    exact (lt_max_of_lt_left one_pos).ne'⟩
  have hρ : ∀ w : ℂ, ‖w‖ ≤ 1 → (ρ w : ℂ) = w := fun w hw => by
    simp [ρ, max_eq_left hw]
  let f : ℂ × ℝ → ℂ × ℝ := fun p => T (ρ p.1, projIcc 0 1 zero_le_one p.2)
  have hf : Continuous f := T.continuous.comp
    ((ρ.continuous.comp continuous_fst).prodMk (continuous_projIcc.comp continuous_snd))
  have hinj : InjOn f (Metric.ball 0 1 ×ˢ Ioo 0 1) := by
    rintro ⟨w, s⟩ ⟨hw, hs⟩ ⟨w', s'⟩ ⟨hw', hs'⟩ h
    obtain ⟨h1, h2⟩ := Prod.mk.injEq .. ▸ hT h
    refine Prod.ext ?_ ?_
    · rw [← hρ w (mem_ball_zero_iff.1 hw).le, h1, hρ w' (mem_ball_zero_iff.1 hw').le]
    · rw [projIcc_of_mem _ (Ioo_subset_Icc_self hs), projIcc_of_mem _ (Ioo_subset_Icc_self hs')] at h2
      exact congrArg Subtype.val h2
  have hopen : ∀ U ⊆ Metric.ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1, IsOpen U → IsOpen (f '' U) :=
    fun U hU hUo => Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl hUo hf.continuousOn
      (hinj.mono hU)
  have hhalf : f ((z : ℂ), 1 / 2) = (a + z, 0) := by
    rw [← hTh z]
    refine congrArg T (Prod.ext (Subtype.ext (hρ _ hz.le)) ?_)
    exact projIcc_of_mem zero_le_one (show (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
  obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1
    (hopen _ Subset.rfl (Metric.isOpen_ball.prod isOpen_Ioo)) (a + z, 0)
    ⟨_, ⟨mem_ball_zero_iff.2 hz, by norm_num⟩, hhalf⟩
  set δ : ℝ := min r (1 - ‖(z : ℂ)‖) with hδ
  have hδ0 : 0 < δ := lt_min hr (by linarith)
  set B : Set (ℂ × ℝ) := Metric.ball (a + (z : ℂ), 0) δ ∩ {q | 0 < q.2} with hB
  have hBc : IsPreconnected B := ((convex_ball _ _).inter
    (convex_halfSpace_gt (LinearMap.snd ℝ ℂ ℝ).isLinear 0)).isPreconnected
  set U₀ := f '' (Metric.ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) (1 / 2))
  set U₁ := f '' (Metric.ball (0 : ℂ) 1 ×ˢ Ioo (1 / 2 : ℝ) 1)
  have hU₀ : IsOpen U₀ := hopen _ (Set.prod_mono Subset.rfl (Ioo_subset_Ioo le_rfl (by norm_num)))
    (Metric.isOpen_ball.prod isOpen_Ioo)
  have hU₁ : IsOpen U₁ := hopen _ (Set.prod_mono Subset.rfl (Ioo_subset_Ioo (by norm_num) le_rfl))
    (Metric.isOpen_ball.prod isOpen_Ioo)
  have hdis : Disjoint U₀ U₁ := by
    rw [Set.disjoint_left]
    rintro _ ⟨⟨w, s⟩, ⟨hw, hs⟩, rfl⟩ ⟨⟨w', s'⟩, ⟨hw', hs'⟩, h⟩
    have hh := hinj ⟨hw', by linarith [hs'.1], hs'.2⟩ ⟨hw, hs.1, by linarith [hs.2]⟩ h
    simp only [Prod.mk.injEq] at hh
    linarith [hs.2, hs'.1]
  have hsub : B ⊆ U₀ ∪ U₁ := by
    rintro q ⟨hq, hq0⟩
    obtain ⟨⟨w, s⟩, ⟨hw, hs⟩, rfl⟩ := hrO (Metric.ball_subset_ball (min_le_left _ _) hq)
    rcases lt_trichotomy s (1 / 2) with h | h | h
    · exact Or.inl ⟨_, ⟨hw, hs.1, h⟩, rfl⟩
    · subst h
      have hq1 : f (w, 1 / 2) = (a + w, 0) := by
        have := hTh (ρ w)
        rw [hρ w (mem_ball_zero_iff.1 hw).le] at this
        rw [← this]
        exact congrArg T (Prod.ext rfl
          (projIcc_of_mem zero_le_one (show (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)))
      rw [hq1] at hq0
      exact absurd hq0 (lt_irrefl (0 : ℝ))
    · exact Or.inr ⟨_, ⟨hw, h, hs.2⟩, rfl⟩
  -- points of the fibre just below and just above the disc
  have key : ∀ s ∈ Ioo (0 : ℝ) 1, s ≠ 1 / 2 → f ((z : ℂ), s) ∈ Metric.ball (a + (z : ℂ), 0) δ →
      f ((z : ℂ), s) ∈ B := by
    intro s hs hne hball
    refine ⟨hball, show 0 < (f ((z : ℂ), s)).2 from lt_of_le_of_ne ?_ fun h0 => hne ?_⟩
    · have := hpos (projIcc 0 1 zero_le_one s)
      simpa [f, show ρ (z : ℂ) = z from Subtype.ext (hρ _ hz.le)] using this
    · set q := f ((z : ℂ), s) with hq
      have hw : ‖q.1 - a‖ < 1 := by
        have h1 : dist q.1 (a + z) < δ :=
          lt_of_le_of_lt (le_max_left _ _) (Metric.mem_ball.1 hball)
        rw [dist_eq_norm] at h1
        have := norm_add_le (q.1 - (a + z)) (z : ℂ)
        rw [show q.1 - (a + z) + z = q.1 - a by ring] at this
        linarith [min_le_right r (1 - ‖(z : ℂ)‖)]
      have h2 : f (q.1 - a, 1 / 2) = q := by
        have := hTh (ρ (q.1 - a))
        rw [hρ _ hw.le] at this
        have h3 : projIcc (0 : ℝ) 1 zero_le_one (1 / 2) = ⟨1 / 2, by norm_num, by norm_num⟩ :=
          projIcc_of_mem _ (by norm_num)
        simp only [f, h3]
        rw [this]
        exact Prod.ext (by simp) h0
      exact (congrArg Prod.snd (hinj ⟨mem_ball_zero_iff.2 hw, by norm_num⟩
        ⟨mem_ball_zero_iff.2 hz, hs⟩ h2)).symm
  have hev : ∀ᶠ s in 𝓝 (1 / 2 : ℝ), s ∈ Ioo (0 : ℝ) 1 ∧
      f ((z : ℂ), s) ∈ Metric.ball (a + (z : ℂ), 0) δ := by
    refine Filter.Eventually.and
      (isOpen_Ioo.mem_nhds (show (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num)) ?_
    have hc : Continuous fun s : ℝ => f ((z : ℂ), s) := hf.comp (by fun_prop)
    exact hc.continuousAt.preimage_mem_nhds (by
      rw [hhalf]; exact Metric.ball_mem_nhds _ hδ0)
  obtain ⟨ε, hε, hεs⟩ := Metric.eventually_nhds_iff.1 hev
  have hlo : ∃ s, s < 1 / 2 ∧ s ∈ Ioo (0 : ℝ) 1 ∧ f ((z : ℂ), s) ∈ B := by
    refine ⟨1 / 2 - ε / 2, by linarith, ?_⟩
    obtain ⟨h1, h2⟩ := hεs (y := 1 / 2 - ε / 2) (by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    exact ⟨h1, key _ h1 (by linarith) h2⟩
  have hhi : ∃ s, 1 / 2 < s ∧ s ∈ Ioo (0 : ℝ) 1 ∧ f ((z : ℂ), s) ∈ B := by
    refine ⟨1 / 2 + ε / 2, by linarith, ?_⟩
    obtain ⟨h1, h2⟩ := hεs (y := 1 / 2 + ε / 2) (by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    exact ⟨h1, key _ h1 (by linarith) h2⟩
  obtain ⟨s₀, hs₀, hs₀', hB₀⟩ := hlo
  obtain ⟨s₁, hs₁, hs₁', hB₁⟩ := hhi
  rcases hBc.subset_or_subset hU₀ hU₁ hdis hsub with h | h
  · exact Set.disjoint_left.1 hdis (h hB₁) ⟨_, ⟨mem_ball_zero_iff.2 hz, hs₁, hs₁'.2⟩, rfl⟩
  · exact Set.disjoint_left.1 hdis ⟨_, ⟨mem_ball_zero_iff.2 hz, hs₀'.1, hs₀⟩, rfl⟩ (h hB₀)

/-- Something that fails: a disk-leaf in the plane of height `0` is not met by a link that stays
in the closed upper half space, so a link that only touches the disc is not allowed. -/
theorem disjoint_flat_diskLeaf_of_nonneg {P : LinkPattern 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ)} {γ : P.Link}
    (G : Clasper γ) (c : G.Constituent) (hc : G.kind c = .diskLeaf) (a : ℂ)
    (hflat : ∀ z, G.piece c z = (a + (z : ℂ), 0)) (hpos : ∀ x, 0 ≤ (γ.toFun x).2) :
    Disjoint (range (G.piece c)) (range γ.toFun) := by
  rw [Set.disjoint_left]
  rintro _ ⟨z, rfl⟩ ⟨x, hx⟩
  obtain ⟨hz, T, hT, hTh, hTs⟩ := (G.diskLeaf_meets c hc).2 z x hx.symm
  obtain ⟨s, hs⟩ := exists_snd_neg_of_thickening
    (by rw [hc]; rfl) a T hT (fun w => (hTh w).trans (hflat w)) hz
  obtain ⟨y, hy⟩ := hTs s
  rw [← hy] at hs
  exact absurd (hpos y) (not_le.2 hs)

/-- Something that satisfies the clauses: a disk-leaf that the link crosses. -/
theorem exists_diskLeaf_meets_link :
    ∃ (P : LinkPattern 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ)) (γ : P.Link) (G : Clasper γ) (c : G.Constituent),
      G.kind c = .diskLeaf ∧ ∃ z x, G.piece c z = γ.toFun x := by
  have h : ((-2 : ℂ), (0 : ℝ)) ∈ range (DiskBandExample.hoopClasper.piece (0 : Fin 2)) ∩
      range DiskBandExample.hoopLink.toFun := by
    rw [DiskBandExample.hoopClasper_meets.1]
    exact rfl
  obtain ⟨⟨z, hz⟩, x, hx⟩ := h
  exact ⟨_, _, DiskBandExample.hoopClasper, (0 : Fin 2), rfl, z, x, hz.trans hx.symm⟩

end Link

/-! ### The I-shaped clasper with a disk-leaf and a leaf -/

/-- The example: the surface of the I-shaped clasper with a disk-leaf and a leaf is the unit disc
about `-2`, the annulus about `2` and the band between them, in the plane of height `0`. -/
theorem surface_mixClasper : mixClasper.surface =
    (fun z : ℂ => ((-2 + z, 0) : ℂ × ℝ)) '' Metric.closedBall 0 1 ∪ range bandFun ∪
      (fun z : ℂ => ((2 + z, 0) : ℂ × ℝ)) '' (Metric.closedBall 0 1 \ Metric.ball 0 (1 / 2)) := by
  rw [Clasper.MixedExample.mix_surface_eq]
  have h0 : range (mixClasper.piece (0 : Fin 2)) =
      (fun z : ℂ => ((-2 + z, 0) : ℂ × ℝ)) '' Metric.closedBall 0 1 := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z, z.2, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, rfl⟩
  have h1 : range (mixClasper.piece (1 : Fin 2)) =
      (fun z : ℂ => ((2 + z, 0) : ℂ × ℝ)) ''
        (Metric.closedBall 0 1 \ Metric.ball 0 (1 / 2)) := by
    rw [← KindSanity.model_leaf_eq_diff]
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z, z.2, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, rfl⟩
  rw [h0, h1]

/-- The example: the centre of the disk-leaf lies on the surface. -/
theorem centre_mem_surface_mixClasper : ((-2 : ℂ), (0 : ℝ)) ∈ mixClasper.surface := by
  rw [surface_mixClasper]
  exact Or.inl (Or.inl ⟨0, by simp, by simp⟩)

/-- Something that fails: the centre of the leaf, in the hole of the annulus, is not on the
surface. -/
theorem centre_notMem_surface_mixClasper : ((2 : ℂ), (0 : ℝ)) ∉ mixClasper.surface := by
  rw [surface_mixClasper]
  rintro ((⟨z, hz, h⟩ | ⟨p, h⟩) | ⟨z, hz, h⟩)
  · have h1 : -2 + z = 2 := congrArg Prod.fst h
    have hz4 : z = 4 := by linear_combination h1
    rw [hz4] at hz
    simp at hz
  · have h1 := abs_bandFun_re_lt_two p
    rw [h] at h1
    simp at h1
  · have h1 : 2 + z = 2 := congrArg Prod.fst h
    have hz0 : z = 0 := by linear_combination h1
    rw [hz0] at hz
    simp at hz

/-- The example: the middle of the band lies on the surface. -/
theorem band_mem_surface_mixClasper : ((0 : ℂ), (0 : ℝ)) ∈ mixClasper.surface := by
  rw [surface_mixClasper]
  refine Or.inl (Or.inr ⟨(⟨1 / 2, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩),
    ?_⟩)
  simp [bandFun, bandY]

/-- The example: the surface of the I-shaped clasper with a disk-leaf and a leaf is connected. -/
theorem isConnected_surface_mixClasper : IsConnected mixClasper.surface :=
  Clasper.MixedExample.mix_isConnected_surface

/-- The example: each component of the I-shaped clasper is its whole surface. -/
theorem component_mixClasper_carrier (K : mixClasper.Component) :
    K.carrier = mixClasper.surface :=
  Clasper.MixedExample.mix_carrier_eq K

/-- The example: the I-shaped clasper has a component. -/
theorem nonempty_component_mixClasper : Nonempty mixClasper.Component :=
  ⟨Clasper.MixedExample.mixComponent⟩

/-- The example: the disk-leaf and the leaf are the constituents of each component of the
I-shaped clasper. -/
theorem component_mixClasper_constituents (K : mixClasper.Component) :
    K.constituents = univ :=
  eq_univ_of_forall fun c => Clasper.MixedExample.mix_mem_constituents K c

/-- The example: the band is an edge of each component of the I-shaped clasper. -/
theorem component_mixClasper_edges (K : mixClasper.Component) : K.edges = univ :=
  eq_univ_of_forall fun e =>
    (Component.target_mem_constituents_iff mixClasper K e false).1
      (Clasper.MixedExample.mix_mem_constituents K _)

/-- The example: the band connects the leaf and the disk-leaf, in either order. -/
theorem connectedBy_mixClasper :
    mixClasper.ConnectedBy () (1 : Fin 2) (0 : Fin 2) ∧
      mixClasper.ConnectedBy () (0 : Fin 2) (1 : Fin 2) :=
  ⟨Or.inr ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩

/-- The example of the source: in this tree clasper without nodes the disk-leaf is adjacent to
the leaf, and the leaf to the disk-leaf. -/
theorem adjacent_mixClasper :
    mixClasper.kind (0 : Fin 2) = .diskLeaf ∧ mixClasper.kind (1 : Fin 2) = .leaf ∧
      mixClasper.Adjacent (0 : Fin 2) (1 : Fin 2) ∧ mixClasper.Adjacent (1 : Fin 2) (0 : Fin 2) :=
  ⟨rfl, rfl, ⟨(), Or.inl ⟨rfl, rfl⟩⟩, ⟨(), Or.inr ⟨rfl, rfl⟩⟩⟩

/-- Something that fails: neither constituent of the I-shaped clasper is adjacent to itself, as
its one edge joins two different constituents. -/
theorem not_adjacent_self_mixClasper (c : Fin 2) : ¬ mixClasper.Adjacent c c := by
  intro h
  obtain ⟨⟨⟩, h0, h1⟩ := (adjacent_self_iff mixClasper c).1 h
  have h01 : (0 : Fin 2) = 1 := h0.trans h1.symm
  exact absurd h01 (by decide)

/-! ### The clasper without constituents, two I-shaped claspers at two heights, the Y-shaped
clasper, the tetrahedral clasper with boxes -/

/-- Degenerate case: the surface of the clasper without constituents is empty. -/
theorem surface_noClasper : noClasper.surface = ∅ :=
  noClasper_surface

/-- Degenerate case: the clasper without constituents has no component. -/
theorem isEmpty_component_noClasper : IsEmpty noClasper.Component :=
  ⟨fun K => by
    obtain ⟨x, hx, -⟩ := K.exists_eq
    rw [noClasper_surface] at hx
    exact hx⟩

open Clasper.DiskBandExample in
/-- Something that fails: the surface of two I-shaped claspers at the heights `0` and `10` is not
connected. -/
theorem not_isConnected_surface_pairClasper : ¬ IsConnected pairClasper.surface := fun h =>
  pairClasper_not_isTree ⟨h, pairClasper_component_isTree⟩

open Clasper.DiskBandExample in
/-- The example: two I-shaped claspers at two heights have two different components. -/
theorem two_components_pairClasper :
    ∃ K₀ K₁ : pairClasper.Component, K₀.carrier ≠ K₁.carrier :=
  pairClasper_two_components

open Clasper.DiskBandExample in
/-- Something that fails: no component of the two I-shaped claspers at two heights holds all four
constituents. -/
theorem component_pairClasper_constituents_ne_univ (K : pairClasper.Component) :
    K.constituents ≠ univ := by
  intro h
  have h0 : ((0 : Fin 2), false) ∈ K.constituents := h ▸ mem_univ _
  have h1 : ((0 : Fin 2), true) ∈ K.constituents := h ▸ mem_univ _
  have z : ConstituentKind.diskLeaf.model := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have e := snd_eq_of_isPreconnected (Component.isConnected pairClasper K).isPreconnected
    (Component.carrier_subset pairClasper K) (h0 (mem_range_self z)) (h1 (mem_range_self z))
  have e' : (0 : ℝ) + ht false = 0 + ht true := e
  norm_num [ht] at e'

open Clasper.DiskBandExample in
/-- Something that fails: constituents of the two I-shaped claspers at different heights are not
adjacent. -/
theorem not_adjacent_pairClasper (c c' : Fin 2) :
    ¬ pairClasper.Adjacent (c, false) (c', true) := by
  rintro ⟨e, ⟨h0, h1⟩ | ⟨h0, h1⟩⟩
  · have a := congrArg Prod.snd h0
    have b := congrArg Prod.snd h1
    exact Bool.false_ne_true (a.symm.trans b)
  · have a := congrArg Prod.snd h0
    have b := congrArg Prod.snd h1
    exact Bool.false_ne_true (b.symm.trans a)

open Clasper.YClasperExample in
/-- The example: the Y-shaped clasper, a node with three disk-leaves, has one component, the whole
surface, which holds its four constituents and its three edges. -/
theorem component_yClasper (K : yClasper.Component) :
    K.carrier = yClasper.surface ∧ K.constituents = univ ∧ K.edges = univ :=
  ⟨carrier_eq K, eq_univ_of_forall fun c => mem_constituents K c, eq_univ_of_forall fun e =>
    (Component.target_mem_constituents_iff yClasper K e false).1 (mem_constituents K _)⟩

open Clasper.YClasperExample in
/-- The example of the source: the node of the Y-shaped clasper is adjacent to each of its three
disk-leaves. -/
theorem adjacent_yClasper (e : Fin 3) :
    yClasper.kind (0 : Fin 4) = .node ∧ yClasper.kind e.succ = .diskLeaf ∧
      yClasper.Adjacent (0 : Fin 4) e.succ :=
  yClasper_node_adjacent e

open Clasper.YClasperExample in
/-- Something that fails: two disk-leaves of the Y-shaped clasper are not adjacent, as every edge
has one end on the node. -/
theorem not_adjacent_yClasper (i j : Fin 3) : ¬ yClasper.Adjacent i.succ j.succ := by
  rintro ⟨e, ⟨h, -⟩ | ⟨h, -⟩⟩
  · exact Fin.succ_ne_zero i h.symm
  · exact Fin.succ_ne_zero j h.symm

open TetrahedralClasper in
/-- The example of the source: a clasper with boxes. In the tetrahedral clasper with four boxes
every constituent is a box with three incident ends, and any two different boxes are adjacent: the
six edges are the edges of a tetrahedron. -/
theorem adjacent_tetrahedralBox {c c' : Fin 4} (h : c ≠ c') :
    (clasper .box rfl).kind c = .box ∧ Nat.card {x // (clasper .box rfl).target x = c} = 3 ∧
      (clasper .box rfl).Adjacent c c' := by
  refine ⟨rfl, (clasper .box rfl).card_ends c, ?_⟩
  have key : ∀ c c' : Fin 4, c ≠ c' →
      ∃ e : Fin 6, lo e = c ∧ hi e = c' ∨ lo e = c' ∧ hi e = c := by decide
  obtain ⟨e, he⟩ := key c c' h
  exact ⟨e, he⟩

end Clasper.SurfaceSanity

namespace Clasper.IncidenceSanity

open Set PlaneClasper
open scoped Manifold ContDiff

/-! ### How many ends are incident to a constituent of each kind -/

section General

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓜 : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold 𝓜 ∞ M] {P : LinkPattern 𝓜 M} {γ : P.Link} (G : Clasper γ)

/-- Every edge has two ends and every end lies on one constituent, so twice the number of edges is
the sum, over the constituents, of the numbers of ends that their kinds prescribe. -/
theorem two_mul_card_edge :
    2 * Fintype.card G.Edge = ∑ c, (G.kind c).ends := by
  classical
  calc 2 * Fintype.card G.Edge = Fintype.card (Σ c, {x // G.target x = c}) := by
        rw [Fintype.card_congr (Equiv.sigmaFiberEquiv G.target), Fintype.card_prod,
          Fintype.card_bool, mul_comm]
    _ = ∑ c, (G.kind c).ends := by
        rw [Fintype.card_sigma]
        exact Finset.sum_congr rfl fun c _ => by rw [← G.card_ends c, Nat.card_eq_fintype_card]

/-- A clasper whose constituents are nodes and boxes has an even number of them. -/
theorem even_card_of_forall_trivalent (h : ∀ c, G.kind c = .node ∨ G.kind c = .box) :
    Even (Fintype.card G.Constituent) := by
  have h2 : 2 * Fintype.card G.Edge = ∑ _c : G.Constituent, 3 := by
    rw [two_mul_card_edge G]
    exact Finset.sum_congr rfl fun c _ => by rcases h c with hc | hc <;> rw [hc] <;> rfl
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h2
  exact (Nat.even_mul.1 ⟨Fintype.card G.Edge, by omega⟩ :
    Even (Fintype.card G.Constituent) ∨ Even 3).resolve_right (by decide)

end General

open Clasper.YClasperExample in
/-- The example: the vertex of the Y-shaped clasper receives ends of three different edges. -/
theorem exists_node_three_edges :
    ∃ (P : LinkPattern 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ)) (γ : P.Link) (G : Clasper γ) (c : G.Constituent),
      G.kind c = .node ∧ ∃ f : Fin 3 → G.Edge × Bool,
        Function.Injective f ∧ (∀ i, G.target (f i) = c) ∧ ∀ i j, (f i).1 = (f j).1 → i = j := by
  refine ⟨_, _, yClasper, (0 : Fin 4), rfl, fun i => (i, false), ?_, fun i => rfl, fun i j h => h⟩
  intro i j h
  exact congrArg Prod.fst h

/-- The example: a box of the tetrahedral clasper has, besides its output end, exactly two ends:
the input ends. -/
theorem exists_box_two_inputs :
    ∃ (P : LinkPattern 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ)) (γ : P.Link) (G : Clasper γ) (c : G.Constituent)
      (h : G.kind c = .box),
      Nat.card {x // G.target x = c ∧ x ≠ G.output ⟨c, h⟩} = 2 := by
  classical
  refine ⟨_, _, TetrahedralClasper.clasper .box rfl, (0 : Fin 4), rfl, ?_⟩
  set G := TetrahedralClasper.clasper .box rfl
  let o : {x // G.target x = (0 : Fin 4)} :=
    ⟨G.output ⟨(0 : Fin 4), rfl⟩, G.target_output _⟩
  have h : Fintype.card {x // G.target x = (0 : Fin 4)} = 3 := by
    rw [← Nat.card_eq_fintype_card]
    exact G.card_ends (0 : Fin 4)
  rw [Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter _
      fun x => x ≠ G.output ⟨(0 : Fin 4), rfl⟩).symm,
    Nat.card_congr (Equiv.subtypeEquivRight (q := fun a => a ≠ o) fun a => by
      simp [o, Subtype.ext_iff]), Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq, h]

/-- The example: the leaf of the I-shaped clasper receives exactly one end. -/
theorem exists_leaf_one_end :
    ∃ (P : LinkPattern 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ)) (γ : P.Link) (G : Clasper γ) (c : G.Constituent),
      G.kind c = .leaf ∧ ∃! x, G.target x = c := by
  refine ⟨_, _, mixClasper, (1 : Fin 2), rfl, ?_⟩
  obtain ⟨h1, h2⟩ := Nat.card_eq_one_iff_unique.1 (mixClasper.card_ends (1 : Fin 2))
  obtain ⟨x, hx⟩ := h2
  exact ⟨x, hx, fun y hy => congrArg Subtype.val (h1.elim ⟨y, hy⟩ ⟨x, hx⟩)⟩

end Clasper.IncidenceSanity

end

/-! ### The model neighbourhood of a basic clasper and its decomposition -/

namespace BasicClasper.ModelSanity

open Set

/-- Something that fails: the middle of the hole of each leaf is not in the model. -/
theorem center_notMem_model (i : Fin 2) : (center i, (0 : ℝ)) ∉ model := by
  rintro ⟨-, h0, h1, -⟩
  fin_cases i
  · norm_num at h0
  · norm_num at h1

/-- Something that fails: a point outside the disc of radius five is not in the model, and
neither is a point at height two. -/
theorem far_notMem_model : ((6 : ℂ), (0 : ℝ)) ∉ model ∧ ((0 : ℂ), (2 : ℝ)) ∉ model := by
  constructor
  · rintro ⟨h, -⟩
    norm_num at h
  · rintro ⟨-, -, -, h⟩
    norm_num at h

/-- The model is a compact solid. -/
theorem isCompact_model : IsCompact model := by
  refine ((isCompact_closedBall (0 : ℂ) 5).prod (isCompact_Icc (a := -(1 : ℝ)) (b := 1)))
    |>.of_isClosed_subset ?_ fun p hp => ⟨mem_closedBall_zero_iff.2 hp.1, abs_le.1 hp.2.2.2⟩
  exact (isClosed_le (f := fun p : ℂ × ℝ => ‖p.1‖) (by fun_prop) continuous_const).inter
    ((isClosed_le (g := fun p : ℂ × ℝ => ‖p.1 - center 0‖) continuous_const (by fun_prop)).inter
      ((isClosed_le (g := fun p : ℂ × ℝ => ‖p.1 - center 1‖) continuous_const (by fun_prop)).inter
        (isClosed_le (f := fun p : ℂ × ℝ => |p.2|) (by fun_prop) continuous_const)))

/-- The annulus of each leaf lies in the model, in the plane of height zero. -/
theorem modelLeaf_subset_model (i : Fin 2) : modelLeaf i ⊆ model := by
  rintro ⟨w, t⟩ ⟨h1, h2, (ht : t = 0)⟩
  subst ht
  have c0 : center 0 = -2 := rfl
  have c1 : center 1 = 2 := rfl
  have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
  have h2' : ‖(2 : ℂ)‖ = 2 := by norm_num
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, c0, c1] at h1 h2
  · refine ⟨?_, ?_, ?_, by norm_num⟩ <;> simp only [c0, c1]
    · have := norm_le_norm_sub_add w (-2)
      rw [norm_neg] at this
      linarith
    · linarith
    · have := norm_sub_norm_le (4 : ℂ) (w - -2)
      rw [show (4 : ℂ) - (w - -2) = -(w - 2) by ring, norm_neg] at this
      linarith
  · refine ⟨?_, ?_, ?_, by norm_num⟩ <;> simp only [c0, c1]
    · have := norm_le_norm_sub_add w 2
      linarith
    · have := norm_sub_norm_le (4 : ℂ) (-(w - 2))
      rw [show (4 : ℂ) - -(w - 2) = w - -2 by ring, norm_neg] at this
      linarith
    · linarith

/-- The band lies in the model, in the plane of height zero. -/
theorem modelEdge_subset_model : modelEdge ⊆ model := by
  rintro ⟨w, t⟩ ⟨h1, h2, h3, h4, (ht : t = 0)⟩
  subst ht
  refine ⟨?_, by linarith, by linarith, by norm_num⟩
  have h := Complex.norm_le_abs_re_add_abs_im w
  simp only at h1 h2 ⊢
  linarith

/-- Each leaf is the annulus of a leaf constituent, moved to its centre in the plane of height
zero: the two descriptions of a leaf agree. -/
theorem modelLeaf_eq_image (i : Fin 2) : modelLeaf i =
    (fun z : ℂ => (center i + z, (0 : ℝ))) '' Clasper.ConstituentKind.leaf.model := by
  ext ⟨w, t⟩
  constructor
  · rintro ⟨h1, h2, (rfl : t = 0)⟩
    exact ⟨w - center i, ⟨h1, h2⟩, Prod.ext (add_sub_cancel _ _) rfl⟩
  · rintro ⟨z, ⟨h1, h2⟩, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨by simpa using h1, by simpa using h2, rfl⟩

/-- The sides of the band run on to the left of `-1`, up to the circle of the left leaf. -/
theorem side_mem_modelEdge : ((-1.01 + 0.25 * Complex.I : ℂ), (0 : ℝ)) ∈ modelEdge := by
  have h0 : (1 : ℝ) ≤ ‖(-1.01 + 0.25 * Complex.I : ℂ) - center 0‖ := by
    rw [Complex.norm_def, Real.one_le_sqrt, Complex.normSq_apply]
    norm_num [center]
  have h1 : (1 : ℝ) ≤ ‖(-1.01 + 0.25 * Complex.I : ℂ) - center 1‖ := by
    rw [Complex.norm_def, Real.one_le_sqrt, Complex.normSq_apply]
    norm_num [center]
  exact ⟨by norm_num, by norm_num, h0, h1, rfl⟩

/-- The two leaves are disjoint. -/
theorem disjoint_modelLeaf : Disjoint (modelLeaf 0) (modelLeaf 1) := by
  rw [Set.disjoint_left]
  rintro ⟨w, t⟩ ⟨-, h0, -⟩ ⟨-, h1, -⟩
  have := norm_sub_le (w - center 0) (w - center 1)
  rw [show w - center 0 - (w - center 1) = 4 by simp [center]; norm_num] at this
  norm_num at this
  simp only at h0 h1
  linarith

/-- The example: the band meets each leaf, at the points `(∓1, 0)` of their outer circles. -/
theorem modelEdge_inter_modelLeaf (i : Fin 2) : (modelEdge ∩ modelLeaf i).Nonempty := by
  fin_cases i
  · exact ⟨(-1, 0), by norm_num [modelEdge, center], by norm_num [modelLeaf, center]⟩
  · exact ⟨(1, 0), by norm_num [modelEdge, center], by norm_num [modelLeaf, center]⟩

/-- The band meets each leaf in an arc of its outer circle, the one facing the other leaf, of
half-angle `Real.arcsin (1/4)`; it meets it in no other point. -/
theorem modelEdge_inter_modelLeaf_eq_arc (i : Fin 2) : modelEdge ∩ modelLeaf i =
    (fun s : ℝ => (center i + (![1, -1] i : ℂ) * (⟨Real.cos s, Real.sin s⟩ : ℂ), (0 : ℝ))) ''
      Icc (-Real.arcsin (1 / 4)) (Real.arcsin (1 / 4)) := by
  have nsq : ∀ w : ℂ, ‖w‖ ^ 2 = w.re * w.re + w.im * w.im := fun w => by
    rw [Complex.sq_norm, Complex.normSq_apply]
  have c0 : center 0 = -2 := rfl
  have c1 : center 1 = 2 := rfl
  ext ⟨w, t⟩
  constructor
  · rintro ⟨⟨hy, hx, h0, h1, (rfl : t = 0)⟩, -, h2, -⟩
    simp only at hy hx h0 h1 h2
    obtain ⟨hy1, hy2⟩ := abs_le.1 hy
    obtain ⟨hx1, hx2⟩ := abs_le.1 hx
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, c0, c1] at h0 h1 h2 ⊢
    · have e := nsq (w - -2)
      rw [le_antisymm h2 h0] at e
      simp at e
      refine ⟨Real.arcsin w.im, ⟨?_, ?_⟩, ?_⟩
      · rw [← Real.arcsin_neg]; exact Real.monotone_arcsin hy1
      · exact Real.monotone_arcsin hy2
      · simp only [Matrix.cons_val_zero]
        rw [Real.cos_arcsin, Real.sin_arcsin (by linarith) (by linarith),
          show 1 - w.im ^ 2 = (w.re + 2) ^ 2 by linarith, Real.sqrt_sq (by linarith)]
        simp [Complex.ext_iff]
    · have e := nsq (w - 2)
      rw [le_antisymm h2 h1] at e
      simp at e
      refine ⟨Real.arcsin (-w.im), ⟨?_, ?_⟩, ?_⟩
      · rw [← Real.arcsin_neg]; exact Real.monotone_arcsin (by linarith)
      · exact Real.monotone_arcsin (by linarith)
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [Real.cos_arcsin, Real.sin_arcsin (by linarith) (by linarith),
          show 1 - (-w.im) ^ 2 = (2 - w.re) ^ 2 by linarith, Real.sqrt_sq (by linarith)]
        simp [Complex.ext_iff]
  · rintro ⟨s, ⟨hs1, hs2⟩, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hm := Real.arcsin_le_pi_div_two (1 / 4 : ℝ)
    have ha : Real.sin (Real.arcsin (1 / 4 : ℝ)) = 1 / 4 := Real.sin_arcsin (by norm_num) (by norm_num)
    have hsin1 : -(1 / 4) ≤ Real.sin s := by
      rw [← ha, ← Real.sin_neg]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hs1
    have hsin2 : Real.sin s ≤ 1 / 4 := by
      rw [← ha]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hm hs2
    have hc : 0 ≤ Real.cos s := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
    have hp := Real.sin_sq_add_cos_sq s
    have hc2 : Real.cos s ≤ 1 := Real.cos_le_one s
    have hc3 : 1 / 2 ≤ Real.cos s := by nlinarith
    have hn : ‖(⟨Real.cos s, Real.sin s⟩ : ℂ)‖ = 1 := by
      rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply]
      linarith
    have far : ∀ w : ℂ, (1 : ℝ) ≤ |w.re| → 1 ≤ ‖w‖ := fun w hw =>
      hw.trans (Complex.abs_re_le_norm w)
    fin_cases i <;>
      simp only [modelEdge, modelLeaf, Set.mem_inter_iff, mem_ofPred_eq, Fin.zero_eta,
        Fin.mk_one, c0, c1, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, neg_mul,
        add_sub_cancel_left, norm_neg, hn, abs_le]
    · refine ⟨⟨⟨by simp; linarith, by simp; linarith⟩, ⟨by simp; linarith, by simp; linarith⟩,
        le_rfl, far _ (le_abs.2 (Or.inr (by simp; linarith))), trivial⟩,
        by norm_num, le_rfl, trivial⟩
    · refine ⟨⟨⟨by simp; linarith, by simp; linarith⟩, ⟨by simp; linarith, by simp; linarith⟩,
        far _ (le_abs.2 (Or.inl (by simp; linarith))), le_rfl, trivial⟩,
        by norm_num, le_rfl, trivial⟩

/-- The model is a neighbourhood of the surface: both leaves and the band lie in its interior. -/
theorem surface_subset_interior_model :
    modelLeaf 0 ∪ modelLeaf 1 ∪ modelEdge ⊆ interior model := by
  have ho : IsOpen {p : ℂ × ℝ | ‖p.1‖ < 5 ∧ 1 / 4 < ‖p.1 - center 0‖ ∧
      1 / 4 < ‖p.1 - center 1‖ ∧ |p.2| < 1} :=
    (isOpen_lt (f := fun p : ℂ × ℝ => ‖p.1‖) (by fun_prop) continuous_const).inter
      ((isOpen_lt (g := fun p : ℂ × ℝ => ‖p.1 - center 0‖) continuous_const (by fun_prop)).inter
        ((isOpen_lt (g := fun p : ℂ × ℝ => ‖p.1 - center 1‖) continuous_const (by fun_prop)).inter
          (isOpen_lt (f := fun p : ℂ × ℝ => |p.2|) (by fun_prop) continuous_const)))
  refine Subset.trans ?_
    (interior_maximal (fun p hp => ⟨hp.1.le, hp.2.1.le, hp.2.2.1.le, hp.2.2.2.le⟩) ho)
  have hc : ∀ i, ‖center i‖ = 2 := fun i => by fin_cases i <;> norm_num [center]
  rintro ⟨w, t⟩ ((⟨h0, h1, (rfl : t = 0)⟩ | ⟨h0, h1, (rfl : t = 0)⟩) | ⟨hy, hx, h0, h1, (rfl : t = 0)⟩)
  · have := norm_le_norm_sub_add w (center 0)
    have h4 := norm_sub_le (w - center 0) (w - center 1)
    rw [show w - center 0 - (w - center 1) = 4 by simp [center]; norm_num] at h4
    norm_num at h4 h0 h1
    refine ⟨?_, ?_, ?_, by norm_num⟩ <;> simp only at * <;> linarith [hc 0]
  · have := norm_le_norm_sub_add w (center 1)
    have h4 := norm_sub_le (w - center 0) (w - center 1)
    rw [show w - center 0 - (w - center 1) = 4 by simp [center]; norm_num] at h4
    norm_num at h4 h0 h1
    refine ⟨?_, ?_, ?_, by norm_num⟩ <;> simp only at * <;> linarith [hc 1]
  · have := Complex.norm_le_abs_re_add_abs_im w
    refine ⟨?_, ?_, ?_, by norm_num⟩ <;> simp only at * <;> linarith

/-- The middle of the band is on neither leaf. -/
theorem zero_mem_modelEdge : ((0 : ℂ), (0 : ℝ)) ∈ modelEdge ∧
    ∀ i, ((0 : ℂ), (0 : ℝ)) ∉ modelLeaf i := by
  refine ⟨by norm_num [modelEdge, center], fun i => ?_⟩
  fin_cases i <;> norm_num [modelLeaf, center]

end BasicClasper.ModelSanity

/-! ### The leaves, the edge and the neighbourhood of a basic clasper -/

noncomputable section

namespace BasicClasper.DecompositionSanity

open Set PlaneDiskLeafReplacement
open scoped Manifold ContDiff

section General

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓜 : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold 𝓜 ∞ M] [SecondCountableTopology M]
  [Fact (Module.finrank ℝ E = 3)] {o : ManifoldOrientation 𝓜 M} (C : BasicClasper 𝓜 o)

/-- The two leaves and the edge lie in the neighbourhood. -/
theorem leaf_edge_subset_nbhd : (∀ i, C.leaf i ⊆ C.nbhd) ∧ C.edge ⊆ C.nbhd :=
  ⟨fun _ => image_subset_range _ _, image_subset_range _ _⟩

/-- The neighbourhood is a compact subset of the interior of the manifold. -/
theorem isCompact_nbhd : IsCompact C.nbhd ∧ C.nbhd ⊆ 𝓜.interior M := by
  have : CompactSpace model := isCompact_iff_compactSpace.1 ModelSanity.isCompact_model
  refine ⟨isCompact_range C.toFun.continuous, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact C.mem_interior x

/-- The two leaves are disjoint. -/
theorem disjoint_leaf : Disjoint (C.leaf 0) (C.leaf 1) :=
  disjoint_image_of_injective C.injective
    (ModelSanity.disjoint_modelLeaf.preimage Subtype.val)

/-- The edge meets each of the two leaves, so that it joins them. -/
theorem edge_inter_leaf_nonempty (i : Fin 2) : (C.edge ∩ C.leaf i).Nonempty := by
  obtain ⟨x, he, hl⟩ := ModelSanity.modelEdge_inter_modelLeaf i
  let y : model := ⟨x, ModelSanity.modelLeaf_subset_model i hl⟩
  exact ⟨C.toFun y, ⟨y, he, rfl⟩, ⟨y, hl, rfl⟩⟩

end General

attribute [local instance] PlaneDiskLeafReplacement.fact_finrank

/-- The example: the neighbourhood of the standard basic clasper is the solid disc with two
holes, times an interval. -/
theorem nbhd_stdBasic : stdBasic.nbhd = model :=
  Subtype.range_coe

/-- The example: leaf `i` of the standard basic clasper is the image of the annulus
`1/2 ≤ ‖z‖ ≤ 1` under `z ↦ (cᵢ + z, 0)`. -/
theorem leaf_stdBasic (i : Fin 2) : stdBasic.leaf i =
    (fun z : ℂ => (center i + z, (0 : ℝ))) '' Clasper.ConstituentKind.leaf.model :=
  (stdBasic_leaf i).trans (ModelSanity.modelLeaf_eq_image i)

/-- The example: the edge of the standard basic clasper is a band, the image of the square, and
runs from the left of `-1` through `0`. -/
theorem edge_stdBasic : stdBasic.edge = range PlaneClasper.bandFun ∧
    ((0 : ℂ), (0 : ℝ)) ∈ stdBasic.edge ∧
      ((-1.01 + 0.25 * Complex.I : ℂ), (0 : ℝ)) ∈ stdBasic.edge := by
  rw [stdBasic_edge, ← modelEdge_eq]
  exact ⟨rfl, ModelSanity.zero_mem_modelEdge.1, ModelSanity.side_mem_modelEdge⟩

/-- Something that fails: the points next to the holes, at distance `2/5` from the centres, are on
neither leaf. -/
theorem nearHole_notMem_modelLeaf (i j : Fin 2) :
    (center i + 2 / 5, (0 : ℝ)) ∉ modelLeaf j := by
  rintro ⟨h0, h1, -⟩
  revert h0 h1
  fin_cases i <;> fin_cases j <;> norm_num [center]

local instance fact_finrank_euclidean : Fact (Module.finrank ℝ (ℝ × ℝ × ℝ) = 3) :=
  ⟨by simp [Module.finrank_prod]⟩

/-- Something that fails: no basic clasper of `ℝ³` with its standard orientation is the mirror
image `(w, t) ↦ (8 - Re w, Im w, t)` of the model, which reverses the orientation. -/
theorem mirror_not_basicClasper :
    ∀ h : (∀ x z : ℝ × ℝ × ℝ, extChartAt 𝓘(ℝ, ℝ × ℝ × ℝ) x z =
        0 + ContinuousLinearEquiv.refl ℝ (ℝ × ℝ × ℝ) (id z)),
      ¬ ∃ C : BasicClasper 𝓘(ℝ, ℝ × ℝ × ℝ) (ManifoldOrientation.ofAffineCharts id 0
          (fun _ => ContinuousLinearEquiv.refl ℝ (ℝ × ℝ × ℝ)) h
          (Orientation.reindex ℝ (ℝ × ℝ × ℝ)
            (finCongr (Fact.out : Module.finrank ℝ (ℝ × ℝ × ℝ) = 3)).symm
            Canon.Skein.StandardBall.orientation)),
        ∀ p : model, C.toFun p = (8 - p.1.1.re, p.1.1.im, p.1.2) := by
  intro hchart
  rintro ⟨C, hC⟩
  obtain ⟨β, hβ, hiso⟩ := C.chart_mem
  let o₀ := Orientation.reindex ℝ (ℝ × ℝ × ℝ)
    (finCongr (Fact.out : Module.finrank ℝ (ℝ × ℝ × ℝ) = 3)).symm
    Canon.Skein.StandardBall.orientation
  let e₀ : (ℝ × ℝ × ℝ) ≃L[ℝ] ℝ × ℝ × ℝ :=
    (ContinuousLinearEquiv.smulLeft (Units.mk0 (1 / 10 : ℝ) (by norm_num))).prodCongr
      (ContinuousLinearEquiv.smulLeft (Units.mk0 (1 / 10 : ℝ) (by norm_num)))
  let T : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun v => (4 + v.1 / 10, v.2.1 / 10, v.2.2 / 10)
  have hT : Continuous T := by fun_prop
  let β₁ : C(SkeinCube, ℝ × ℝ × ℝ) := ⟨fun q => T q.1, hT.comp continuous_subtype_val⟩
  have h₁ : β₁ ∈ SkeinCube.orientedCharts
      (ManifoldOrientation.ofAffineCharts id 0 _ hchart o₀) := by
    have key := ThickHalfPlane.mem_orientedCharts_ofAffineCharts_add _ _ _ hchart T hT univ
      isOpen_univ (subset_univ _) (4, 0, 0) e₀ (fun v _ => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
          simp [T, e₀, Units.smul_def] <;> ring)
    rw [ThickHalfPlane.orientation_map_axes (by norm_num)] at key
    exact key
  have hmirror : C.toFun.comp modelChart = β₁.comp SkeinCube.reflect := by
    ext1 p
    show C.toFun (modelChart p) = T (SkeinCube.reflect p).1
    rw [hC]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp [modelChart, T, SkeinCube.reflect] <;> ring
  rw [hmirror] at hiso
  exact AffineMirror.noMirrorJoin_ofAffineCharts id continuous_id Function.injective_id 0 _
    hchart o₀ (ContinuousLinearEquiv.refl ℝ _)
    (by
      simp only [o₀]
      rw [ThickHalfPlane.orientation_reindex_reindex_symm]
      exact congrFun (congrArg DFunLike.coe (Orientation.map_refl (R := ℝ) (M := ℝ × ℝ × ℝ)
        (ι := Fin 3))) _)
    β₁ h₁ β hβ (SphereDiscSizing.isotopicBalls_symm hiso)

/-- The orientation of the thickening is a normalisation only: the mirror image of the surface of
the model is the surface of a basic clasper, thickened in the opposite direction. -/
theorem mirrored_surface_basicClasper :
    ∀ h : (∀ x z : ℝ × ℝ × ℝ, extChartAt 𝓘(ℝ, ℝ × ℝ × ℝ) x z =
        0 + ContinuousLinearEquiv.refl ℝ (ℝ × ℝ × ℝ) (id z)),
      ∃ C : BasicClasper 𝓘(ℝ, ℝ × ℝ × ℝ) (ManifoldOrientation.ofAffineCharts id 0
          (fun _ => ContinuousLinearEquiv.refl ℝ (ℝ × ℝ × ℝ)) h
          (Orientation.reindex ℝ (ℝ × ℝ × ℝ)
            (finCongr (Fact.out : Module.finrank ℝ (ℝ × ℝ × ℝ) = 3)).symm
            Canon.Skein.StandardBall.orientation)),
        (∀ i, C.leaf i = (fun p : ℂ × ℝ => (8 - p.1.re, p.1.im, p.2)) '' modelLeaf i) ∧
          C.edge = (fun p : ℂ × ℝ => (8 - p.1.re, p.1.im, p.2)) '' modelEdge := by
  intro hchart
  let g : C(model, ℝ × ℝ × ℝ) := ⟨fun p => (8 - p.1.1.re, p.1.1.im, -p.1.2), by fun_prop⟩
  let o₀ := Orientation.reindex ℝ (ℝ × ℝ × ℝ)
    (finCongr (Fact.out : Module.finrank ℝ (ℝ × ℝ × ℝ) = 3)).symm
    Canon.Skein.StandardBall.orientation
  let a : ℝˣ := Units.mk0 (-(1 / 10)) (by norm_num)
  let b : ℝˣ := Units.mk0 (1 / 10) (by norm_num)
  let e₀ : (ℝ × ℝ × ℝ) ≃L[ℝ] ℝ × ℝ × ℝ :=
    (ContinuousLinearEquiv.smulLeft a).prodCongr
      ((ContinuousLinearEquiv.smulLeft b).prodCongr (ContinuousLinearEquiv.smulLeft a))
  let T : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun v => (4 - v.1 / 10, v.2.1 / 10, -(v.2.2 / 10))
  have hT : Continuous T := by fun_prop
  have horient : Orientation.map (Fin 3) e₀.toLinearEquiv Canon.Skein.StandardBall.orientation =
      Canon.Skein.StandardBall.orientation := by
    rw [Orientation.map_eq_iff_det_pos _ _ (by simp)]
    have he : (e₀.toLinearEquiv : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) =
        LinearMap.prodMap ((a : ℝ) • LinearMap.id)
          (LinearMap.prodMap ((b : ℝ) • LinearMap.id) ((a : ℝ) • LinearMap.id)) :=
      LinearMap.ext fun v => by simp [e₀, Units.smul_def]
    rw [he, LinearMap.det_prodMap, LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_smul]
    norm_num [a, b]
  have hmem : g.comp modelChart ∈ SkeinCube.orientedCharts
      (ManifoldOrientation.ofAffineCharts id 0 _ hchart o₀) := by
    have key := ThickHalfPlane.mem_orientedCharts_ofAffineCharts_add _ _ _ hchart T hT univ
      isOpen_univ (subset_univ _) (4, 0, 0) e₀ (fun v _ => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
          simp [T, e₀, a, b, Units.smul_def] <;> ring)
    rw [horient] at key
    refine Eq.mp ?_ key
    congr 1
    ext1 p
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [g, modelChart, T] <;> ring
  let C : BasicClasper 𝓘(ℝ, ℝ × ℝ × ℝ)
      (ManifoldOrientation.ofAffineCharts id 0 _ hchart o₀) :=
    { toFun := g
      injective := fun x y hxy => by
        simp only [g, ContinuousMap.coe_mk, Prod.mk.injEq, sub_right_inj, neg_inj] at hxy
        exact Subtype.ext (Prod.ext (Complex.ext hxy.1 hxy.2.1) hxy.2.2)
      mem_interior := fun x => BoundarylessManifold.isInteriorPoint
      chart_mem := ⟨_, hmem,
        SkeinCube.mem_isotopicBalls_self (SkeinCube.isTameBall_of_mem_orientedCharts _ hmem)⟩ }
  have himage : ∀ S : Set (ℂ × ℝ), S ⊆ model → (∀ p ∈ S, p.2 = 0) →
      g '' (((↑) : model → ℂ × ℝ) ⁻¹' S) =
        (fun p : ℂ × ℝ => (8 - p.1.re, p.1.im, p.2)) '' S := by
    intro S hS h0
    apply Subset.antisymm
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨p, hp, by simp [g, h0 _ hp]⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨⟨p, hS hp⟩, hp, by simp [g, h0 _ hp]⟩
  exact ⟨C, fun i => himage _ (ModelSanity.modelLeaf_subset_model i) fun _ hp => hp.2.2,
    himage _ ModelSanity.modelEdge_subset_model fun _ hp => hp.2.2.2.2⟩

local instance secondCountableTopology_halfPlane : SecondCountableTopology (EuclideanHalfSpace 2) :=
  Topology.IsInducing.subtypeVal.secondCountableTopology

local instance fact_finrank_thick :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) = 3) :=
  ⟨by simp [Module.finrank_prod]⟩

/-- Something that fails: for no orientation of the thickened half plane is the image of the model
under `(w, t) ↦ (Im w + 5, Re w, t)`, which touches the boundary at `w = -5i`, a basic
clasper. -/
theorem boundaryTouch_not_basicClasper :
    ¬ ∃ (o : ManifoldOrientation ((𝓡∂ 2).prod (𝓡∂ 1))
        (EuclideanHalfSpace 2 × Icc (-1 : ℝ) 1))
      (C : BasicClasper ((𝓡∂ 2).prod (𝓡∂ 1)) o),
      ∀ p : model, C.toFun p =
        (⟨!₂[max (p.1.1.im + 5) 0, p.1.1.re], le_max_right (p.1.1.im + 5) 0⟩,
          ThickenedOrientation.clamp p.1.2) := by
  rintro ⟨o, C, hC⟩
  let p : model := ⟨(-5 * Complex.I, 0), by
    have h0 : (1 / 4 : ℝ) ≤ ‖(-5 * Complex.I : ℂ) - center 0‖ :=
      le_trans (by norm_num [center]) (Complex.abs_im_le_norm _)
    have h1 : (1 / 4 : ℝ) ≤ ‖(-5 * Complex.I : ℂ) - center 1‖ :=
      le_trans (by norm_num [center]) (Complex.abs_im_le_norm _)
    exact ⟨by simp, h0, h1, by simp⟩⟩
  have h := C.mem_interior p
  rw [hC, ModelWithCorners.interior_prod] at h
  have h' := h.1
  simp only [ModelWithCorners.interior, mem_ofPred_eq, ModelWithCorners.IsInteriorPoint,
    extChartAt_self_apply, interior_range_modelWithCornersEuclideanHalfSpace] at h'
  simp [p, modelWithCornersEuclideanHalfSpace] at h'

end BasicClasper.DecompositionSanity

/-! ### The associated link of a basic clasper and surgery along a framed link -/

namespace BasicClasper.SurgerySanity

open Set unitInterval
open scoped Manifold ContDiff

section General

variable {M : Type*} [TopologicalSpace M] (L : FramedLink M)

/-- A point of the frontier torus and the point of the new solid torus glued to it are one point
of the surgered space. -/
theorem surgered_glue (k : L.ι) (ζ : Circle) (q : FramedLink.squareFrontier)
    (h : L.toFun k (ζ, q) ∈ L.tubeExterior) :
    (Quot.mk _ (.inl ⟨L.toFun k (ζ, q), h⟩) : L.Surgered) =
      Quot.mk _ (.inr ⟨k, ⟨ζ, mem_closedBall_zero_iff.2 (Circle.norm_coe ζ).le⟩, q⟩) :=
  Quot.sound (FramedLink.SurgerySanity.surgeryGluing_toFun L k ζ q h)

/-- A point off every tube is identified with no other point of the surgered space. -/
theorem surgered_inl_injective_off (x : L.tubeExterior) (hx : ∀ k, (x : M) ∉ range (L.toFun k))
    (b : L.tubeExterior ⊕ (Σ _ : L.ι, Metric.closedBall (0 : ℂ) 1 × FramedLink.squareFrontier))
    (h : (Quot.mk _ (.inl x) : L.Surgered) = Quot.mk _ b) : b = .inl x := by
  have key : ∀ a c, L.SurgeryGluing a c → (a = .inl x) = (c = .inl x) := by
    rintro a c ⟨k, ζ, q, hm, rfl, rfl⟩
    simp only [Sum.inl.injEq, reduceCtorEq, eq_iff_iff, iff_false]
    exact fun e => hx k ⟨(ζ, q), congrArg Subtype.val e⟩
  have := congrArg (Quot.lift (fun a => a = Sum.inl x) key) h
  exact (iff_of_eq this).1 rfl

/-- The inside of a new solid torus is identified with no other point of the surgered space: in
particular it is no point of the exterior. -/
theorem surgered_inr_injective_inside (k : L.ι) (w : Metric.closedBall (0 : ℂ) 1)
    (q : FramedLink.squareFrontier) (hw : ‖(w : ℂ)‖ < 1)
    (b : L.tubeExterior ⊕ (Σ _ : L.ι, Metric.closedBall (0 : ℂ) 1 × FramedLink.squareFrontier))
    (h : (Quot.mk _ (.inr ⟨k, w, q⟩) : L.Surgered) = Quot.mk _ b) : b = .inr ⟨k, w, q⟩ := by
  have key : ∀ a c, L.SurgeryGluing a c → (a = .inr ⟨k, w, q⟩) = (c = .inr ⟨k, w, q⟩) := by
    intro a c hac
    have ha : a ≠ .inr ⟨k, w, q⟩ := fun e =>
      FramedLink.SurgerySanity.not_surgeryGluing_inr L _ c (e ▸ hac)
    have hc : c ≠ .inr ⟨k, w, q⟩ := fun e =>
      FramedLink.SurgerySanity.not_surgeryGluing_of_norm_lt L a k w q hw (e ▸ hac)
    simp [ha, hc]
  have := congrArg (Quot.lift (fun a => a = Sum.inr ⟨k, w, q⟩) key) h
  exact (iff_of_eq this).1 rfl

/-- Degenerate case: surgery along the link without components changes nothing. -/
theorem surgered_bijective_of_isEmpty [IsEmpty L.ι] : ∃ f : M → L.Surgered,
    Function.Bijective f ∧ ∀ x, ∃ h : x ∈ L.tubeExterior, f x = Quot.mk _ (.inl ⟨x, h⟩) := by
  refine ⟨fun x => Quot.mk _ (.inl ⟨x, FramedLink.SurgerySanity.mem_tubeExterior_of_notMem_range L
    fun k => isEmptyElim k⟩), ⟨fun x y h => ?_, fun z => ?_⟩, fun _ => ⟨_, rfl⟩⟩
  · exact (congrArg Subtype.val
      (Sum.inl.inj (surgered_inl_injective_off L _ (fun k => isEmptyElim k) _ h))).symm
  · obtain ⟨a | b, rfl⟩ := Quot.exists_rep z
    · exact ⟨a, rfl⟩
    · exact isEmptyElim b.1

/-- Surgery on the link without components gives back the manifold, topology included. -/
theorem surgered_homeomorph_of_isEmpty [IsEmpty L.ι] : Nonempty (L.Surgered ≃ₜ M) := by
  have hext : ∀ x, x ∈ L.tubeExterior := fun x => by
    rw [FramedLink.SurgerySanity.tubeExterior_eq_univ L]; trivial
  have hr : ∀ a b, L.SurgeryGluing a b →
      Sum.elim Subtype.val (fun y => isEmptyElim y.1) a =
        (Sum.elim Subtype.val (fun y => isEmptyElim y.1) b : M) :=
    fun _ _ ⟨k, _⟩ => isEmptyElim k
  exact ⟨{ toFun := Quot.lift _ hr
           invFun := fun x => Quot.mk _ (Sum.inl ⟨x, hext x⟩)
           left_inv := by
             rintro ⟨a | y⟩
             · rfl
             · exact isEmptyElim y.1
           right_inv := fun _ => rfl
           continuous_toFun := continuous_quot_lift hr (continuous_subtype_val.sumElim
             (continuous_iff_continuousAt.2 fun y => isEmptyElim y.1))
           continuous_invFun := continuous_quot_mk.comp
             (continuous_inl.comp (continuous_id.subtype_mk hext)) }⟩

/-- In a Hausdorff space, surgery is the identity off the tubes: the complement of the closed
tubes is an open subspace of the surgered space. -/
theorem surgered_isOpenEmbedding_off [T2Space M] :
    Topology.IsOpenEmbedding fun x : ↥(⋃ k, range (L.toFun k))ᶜ =>
      (Quot.mk _ (.inl ⟨x, FramedLink.SurgerySanity.mem_tubeExterior_of_notMem_range L
        fun k hk => x.2 (mem_iUnion.2 ⟨k, hk⟩)⟩) : L.Surgered) := by
  set U := (⋃ k, range (L.toFun k))ᶜ with hU
  have hUo : IsOpen U :=
    (isClosed_iUnion_of_finite fun k =>
      (isCompact_range (L.toFun k).continuous).isClosed).isOpen_compl
  refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_quot_mk.comp (continuous_inl.comp (continuous_subtype_val.subtype_mk _)))
    (fun x y h => ?_) fun V hV => ?_
  · exact Subtype.ext (congrArg Subtype.val (Sum.inl.inj (surgered_inl_injective_off L _
      (fun k hk => x.2 (mem_iUnion.2 ⟨k, hk⟩)) _ h))).symm
  · obtain ⟨W, hW, rfl⟩ := hV
    refine isQuotientMap_quot_mk.isOpen_preimage.1 (isOpen_sum_iff.2 ⟨?_, ?_⟩)
    · convert (hW.inter hUo).preimage
        (continuous_subtype_val : Continuous (Subtype.val : L.tubeExterior → M)) using 1
      ext a
      constructor
      · rintro ⟨x, hx, hxa⟩
        have := Sum.inl.inj (surgered_inl_injective_off L _
          (fun k hk => x.2 (mem_iUnion.2 ⟨k, hk⟩)) _ hxa)
        rw [this]
        exact ⟨hx, x.2⟩
      · rintro ⟨ha, haU⟩
        exact ⟨⟨a, haU⟩, ha, rfl⟩
    · convert isOpen_empty using 1
      refine eq_empty_of_forall_notMem fun b => ?_
      rintro ⟨x, -, hxb⟩
      exact Sum.inr_ne_inl (surgered_inl_injective_off L _
        (fun k hk => x.2 (mem_iUnion.2 ⟨k, hk⟩)) _ hxb)

/-- The framing of surgery: each parallel `ζ ↦ L k (ζ, q)` on a frontier torus bounds a disc in
the surgered space. -/
theorem surgered_parallel_bounds_disc (k : L.ι) (q : FramedLink.squareFrontier) :
    ∃ D : C(Metric.closedBall (0 : ℂ) 1, L.Surgered), ∀ ζ : Circle,
      ∃ h, D ⟨ζ, mem_closedBall_zero_iff.2 (Circle.norm_coe ζ).le⟩ =
        Quot.mk _ (.inl ⟨L.toFun k (ζ, q), h⟩) := by
  refine ⟨⟨fun w => Quot.mk _ (.inr ⟨k, w, q⟩), continuous_quot_mk.comp (continuous_inr.comp
    (continuous_sigmaMk.comp (continuous_id.prodMk continuous_const)))⟩, fun ζ => ?_⟩
  exact ⟨(FramedLink.SurgerySanity.toFun_mem_tubeExterior_iff L k _).2 q.2,
    (surgered_glue L k ζ q _).symm⟩

/-- The link with the surgery of links in the 3-sphere used for the Reshetikhin–Turaev invariant:
for a framed link in `ℝ³`, the one point compactification of the surgered space is that surgery,
by a homeomorphism which is the identity on the exterior. -/
theorem surgered_homeomorph_surgery (K : FramedLink (ℝ × ℝ × ℝ)) :
    ∃ e : OnePoint K.Surgered ≃ₜ K.surgery, ∀ x : K.tubeExterior,
      e ((Quot.mk _ (.inl x) : K.Surgered) : OnePoint K.Surgered) =
        ((Quot.mk _ (.inl x) : Quot K.SurgeryGlue) : K.surgery) := by
  have hrange : range Circle.toUnitSquare = FramedLink.squareFrontier := by
    rw [Circle.range_toUnitSquare]
    ext p
    simp [FramedLink.squareFrontier, Set.Icc.coe_eq_zero, Set.Icc.coe_eq_one]
  let τ : Circle ≃ₜ FramedLink.squareFrontier :=
    Circle.isClosedEmbedding_toUnitSquare.toIsEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr hrange)
  have hτ : ∀ θ : Circle, (τ θ : I × I) = θ.toUnitSquare := fun _ => rfl
  let f : K.tubeExterior ⊕ (Σ _ : K.ι, Metric.closedBall (0 : ℂ) 1 × FramedLink.squareFrontier) →
      K.exterior ⊕ (Σ _ : K.ι, Metric.closedBall (0 : ℂ) 1 × Circle) :=
    Sum.map id fun x => ⟨x.1, x.2.1, τ.symm x.2.2⟩
  let f' : K.exterior ⊕ (Σ _ : K.ι, Metric.closedBall (0 : ℂ) 1 × Circle) →
      K.tubeExterior ⊕ (Σ _ : K.ι, Metric.closedBall (0 : ℂ) 1 × FramedLink.squareFrontier) :=
    Sum.map id fun x => ⟨x.1, x.2.1, τ x.2.2⟩
  have hf : Continuous f := continuous_id.sumMap (continuous_sigma fun k =>
    continuous_sigmaMk.comp (continuous_fst.prodMk (τ.symm.continuous.comp continuous_snd)))
  have hf' : Continuous f' := continuous_id.sumMap (continuous_sigma fun k =>
    continuous_sigmaMk.comp (continuous_fst.prodMk (τ.continuous.comp continuous_snd)))
  have h1 : ∀ a b, K.SurgeryGluing a b →
      Quot.mk K.SurgeryGlue (f a) = Quot.mk K.SurgeryGlue (f b) := by
    rintro _ _ ⟨k, ζ, q, h, rfl, rfl⟩
    have hq : (q : I × I) = (τ.symm q).toUnitSquare := by rw [← hτ, τ.apply_symm_apply]
    refine Quot.sound ⟨k, ζ, τ.symm q, ?_, ?_, rfl⟩
    · exact (congrArg (fun r => K.toFun k (ζ, r) ∈ K.exterior) hq).mp h
    · exact congrArg Sum.inl (Subtype.ext (congrArg (fun r => K.toFun k (ζ, r)) hq))
  have h2 : ∀ a b, K.SurgeryGlue a b →
      Quot.mk K.SurgeryGluing (f' a) = Quot.mk K.SurgeryGluing (f' b) := by
    rintro _ _ ⟨k, ζ, θ, h, rfl, rfl⟩
    exact Quot.sound ⟨k, ζ, τ θ, h, rfl, rfl⟩
  let e : K.Surgered ≃ₜ Quot K.SurgeryGlue :=
    { toFun := Quot.lift (fun a => Quot.mk K.SurgeryGlue (f a)) h1
      invFun := Quot.lift (fun a => Quot.mk K.SurgeryGluing (f' a)) h2
      left_inv := by
        rintro ⟨a | ⟨k, w, q⟩⟩
        · rfl
        · exact congrArg (fun r => Quot.mk K.SurgeryGluing (.inr ⟨k, w, r⟩)) (τ.apply_symm_apply q)
      right_inv := by
        rintro ⟨a | ⟨k, w, θ⟩⟩
        · rfl
        · exact congrArg (fun r => Quot.mk K.SurgeryGlue (.inr ⟨k, w, r⟩)) (τ.symm_apply_apply θ)
      continuous_toFun := continuous_quot_lift h1 (continuous_quot_mk.comp hf)
      continuous_invFun := continuous_quot_lift h2 (continuous_quot_mk.comp hf') }
  exact ⟨Homeomorph.onePointCongr e, fun _ => rfl⟩

end General

section Basic

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓜 : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold 𝓜 ∞ M] [SecondCountableTopology M]
  [Fact (Module.finrank ℝ E = 3)] {o : ManifoldOrientation 𝓜 M} (C : BasicClasper 𝓜 o)

/-- The associated link has two components, both inside the neighbourhood. -/
theorem associatedLink_two :
    Nat.card C.associatedLink.ι = 2 ∧ ∀ i, range (C.associatedLink.toFun i) ⊆ C.nbhd := by
  refine ⟨Nat.card_fin 2, fun i => ?_⟩
  rintro _ ⟨x, rfl⟩
  exact ⟨modelClasp.toFun i x, rfl⟩

/-- Surgery on a basic clasper keeps each point outside the neighbourhood, and identifies no two
of them: it changes the manifold inside the neighbourhood alone. -/
theorem surgery_injective_off_nbhd : ∃ f : ↥(C.nbhd)ᶜ → C.Surgery, Function.Injective f ∧
    ∀ x : ↥(C.nbhd)ᶜ, ∃ h : (x : M) ∈ C.associatedLink.tubeExterior, f x = Quot.mk _ (.inl ⟨x, h⟩) := by
  have hoff : ∀ (x : ↥(C.nbhd)ᶜ) k, (x : M) ∉ range (C.associatedLink.toFun k) :=
    fun x k h => x.2 ((associatedLink_two C).2 k h)
  refine ⟨fun x => Quot.mk _ (.inl ⟨x,
    FramedLink.SurgerySanity.mem_tubeExterior_of_notMem_range _ (hoff x)⟩), fun x y h => ?_,
    fun x => ⟨_, rfl⟩⟩
  exact Subtype.ext (congrArg Subtype.val
    (Sum.inl.inj (surgered_inl_injective_off _ _ (hoff x) _ h))).symm

/-- Surgery on a basic clasper adds points: the cores of the two new solid tori are no points of
the exterior of the associated link. -/
theorem surgery_core_ne (i : Fin 2) (q : FramedLink.squareFrontier)
    (x : C.associatedLink.tubeExterior) :
    (Quot.mk _ (.inr ⟨i, ⟨0, Metric.mem_closedBall_self zero_le_one⟩, q⟩) : C.Surgery) ≠
      Quot.mk _ (.inl x) :=
  fun h => Sum.inl_ne_inr
    (surgered_inr_injective_inside C.associatedLink i _ q (norm_zero.trans_lt zero_lt_one) _ h)

end Basic

/-- The sense of the clasp: over the upper crossing point `3i/2` the first core passes below the
second; the cores run anticlockwise, so the crossing is negative. -/
theorem claspFun_crossings (ζ₀ ζ₁ : Circle) (h₀ : (ζ₀ : ℂ) = 4 / 5 + 3 / 5 * Complex.I)
    (h₁ : (ζ₁ : ℂ) = -4 / 5 + 3 / 5 * Complex.I) :
    claspFun 0 (ζ₀, ⟨1 / 2, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩) =
        (3 / 2 * Complex.I, -(9 / 20)) ∧
      claspFun 1 (ζ₁, ⟨1 / 2, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩) =
        (3 / 2 * Complex.I, 0) := by
  refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩ <;>
    simp [claspFun, center, h₀, h₁] <;> (try ring_nf)

/-- **The linking number of the clasp.**  With the first two coordinates of space read as a complex
number, the cores of the two tubes are knots with the linking number `-1`, and with no other. -/
theorem clasp_linkingNumber :
    ∃ A B : ParametrizedKnot,
      (∀ z : Circle, ((⟨A z 0, A z 1⟩ : ℂ), A z 2) =
        claspFun 0 (z, ⟨1 / 2, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩)) ∧
      (∀ z : Circle, ((⟨B z 0, B z 1⟩ : ℂ), B z 2) =
        claspFun 1 (z, ⟨1 / 2, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩)) ∧
      ∀ n : ℤ, A.IsLinkingNumber B n ↔ n = -1 := by
  have h := ClaspedCircles.isLinkingNumber_tilted (e := -1) (s := -3 / 4) (n := -1) (by norm_num)
    (.inr rfl) (by norm_num)
  refine ⟨_, _, fun z => ?_, fun z => ?_, fun n =>
    ⟨fun hn => MeridianCurves.isLinkingNumber_unique _ _ n _ hn h, fun hn => hn ▸ h⟩⟩
  all_goals
    rw [ClaspedCircles.tilted_apply]
    refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [claspFun, center]

/-- The two circles clasp one another: the first core bounds the flat disc
`w ↦ (c₀ + 5w/2, -3/4 Im w)`, and the second core meets that disc in exactly one point. -/
theorem existsUnique_clasp :
    ∃! ζ : Circle, ∃ w : ℂ, ‖w‖ ≤ 1 ∧
      claspFun 1 (ζ, ⟨1 / 2, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩) =
        (center 0 + (5 / 2 : ℝ) * w, -(3 / 4) * w.im) := by
  refine ⟨⟨-1, by simp [Submonoid.unitSphere]⟩, ⟨3 / 5, by norm_num, ?_⟩, ?_⟩
  · refine Prod.ext ?_ ?_ <;> simp [claspFun, center]
    norm_num
  · rintro ζ ⟨w, hw, h⟩
    have h1 := congrArg Prod.snd h
    have hre := congrArg (fun p : ℂ × ℝ => p.1.re) h
    have him := congrArg (fun p : ℂ × ℝ => p.1.im) h
    simp [claspFun, center] at h1 hre him
    have hw' := abs_le.1 ((Complex.abs_re_le_norm w).trans hw)
    have hz : (ζ : ℂ).re * (ζ : ℂ).re + (ζ : ℂ).im * (ζ : ℂ).im = 1 := by
      rw [← Complex.normSq_apply, Circle.normSq_coe]
    have hi : (ζ : ℂ).im = 0 := by linarith
    rw [hi] at hz
    have hr : (ζ : ℂ).re = -1 := by
      rcases mul_self_eq_one_iff.1 (by linarith : (ζ : ℂ).re * (ζ : ℂ).re = 1) with e | e
      · linarith
      · exact e
    exact Circle.ext (Complex.ext (by simp [hr]) (by simp [hi]))

/-- The framing of each clasped circle is untwisted: a parallel on the top of its tube bounds a
disc that misses its core, so that it does not link it. -/
theorem claspFun_parallel_disc (i : Fin 2) :
    ∃ D : ℂ → ℂ × ℝ, Continuous D ∧
      (∀ ζ : Circle,
        D ζ = claspFun i (ζ, 1, ⟨1 / 2, by norm_num, by norm_num⟩)) ∧
      ∀ (w : ℂ) (ζ : Circle), D w ≠
        claspFun i (ζ, ⟨1 / 2, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩) := by
  refine ⟨fun w => (center i + (5 / 2 : ℝ) * w, ![-3 / 4, 0] i * w.im + 1 / 10), by fun_prop,
    fun ζ => ?_, fun w ζ h => ?_⟩
  · simp [claspFun]
    norm_num
  · simp [claspFun] at h
    obtain ⟨hw, hz⟩ := h
    rw [hw] at hz
    norm_num at hz

/-- The value on the core of a solid torus: surgery on the whole solid torus gives a solid torus,
with a disc bounded by each parallel of the frontier. -/
theorem surgered_solidTorus : Nonempty
    (({ ι := Unit, toFun := fun _ => ContinuousMap.id _, injective := fun _ _ h => Prod.ext rfl h } :
      FramedLink (Circle × I × I)).Surgered ≃ₜ
      Metric.closedBall (0 : ℂ) 1 × Circle) := by
  set L := ({ ι := Unit, toFun := fun _ => ContinuousMap.id _, injective := fun _ _ h => Prod.ext rfl h } :
      FramedLink (Circle × I × I)) with hL
  have hrange : range Circle.toUnitSquare = FramedLink.squareFrontier := by
    rw [Circle.range_toUnitSquare]
    ext p
    simp [FramedLink.squareFrontier, Set.Icc.coe_eq_zero, Set.Icc.coe_eq_one]
  let τ : Circle ≃ₜ FramedLink.squareFrontier :=
    Circle.isClosedEmbedding_toUnitSquare.toIsEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr hrange)
  have hmem : ∀ a : L.tubeExterior, (a : Circle × I × I).2 ∈ FramedLink.squareFrontier :=
    fun a => (FramedLink.SurgerySanity.toFun_mem_tubeExterior_iff L () a.1).1 a.2
  let f : L.tubeExterior ⊕
      (Σ _ : L.ι, Metric.closedBall (0 : ℂ) 1 × FramedLink.squareFrontier) →
      Metric.closedBall (0 : ℂ) 1 × Circle :=
    Sum.elim (fun a => (⟨(a : Circle × I × I).1,
        mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩, τ.symm ⟨_, hmem a⟩))
      fun x => (x.2.1, τ.symm x.2.2)
  have hv : Continuous fun a : L.tubeExterior => (a : Circle × I × I) := continuous_subtype_val
  have hf : Continuous f := Continuous.sumElim
    (((continuous_subtype_val.comp (continuous_fst.comp hv)).subtype_mk _).prodMk
      (τ.symm.continuous.comp ((continuous_snd.comp hv).subtype_mk hmem)))
    (continuous_sigma fun _ => continuous_fst.prodMk (τ.symm.continuous.comp continuous_snd))
  have h1 : ∀ a b, L.SurgeryGluing a b → f a = f b := by
    rintro _ _ ⟨k, ζ, q, h, rfl, rfl⟩
    rfl
  refine ⟨{ toFun := Quot.lift f h1
            invFun := fun y => Quot.mk _ (.inr ⟨(), y.1, τ y.2⟩)
            left_inv := ?_
            right_inv := fun y => Prod.ext rfl (τ.symm_apply_apply y.2)
            continuous_toFun := continuous_quot_lift h1 hf
            continuous_invFun := continuous_quot_mk.comp (continuous_inr.comp
              (continuous_sigmaMk.comp
                (continuous_fst.prodMk (τ.continuous.comp continuous_snd)))) }⟩
  rintro ⟨a | ⟨k, w, q⟩⟩
  · exact ((surgered_glue L () (a : Circle × I × I).1 ⟨_, hmem a⟩ a.2).trans
      (congrArg (fun r => Quot.mk L.SurgeryGluing (Sum.inr ⟨(), _, r⟩))
        (τ.apply_symm_apply ⟨_, hmem a⟩).symm)).symm
  · exact congrArg (fun r => Quot.mk L.SurgeryGluing (Sum.inr ⟨k, w, r⟩)) (τ.apply_symm_apply q)

end BasicClasper.SurgerySanity

/-! ### Replacing a clasper by basic claspers -/

namespace Clasper.ReplacementSanity

open Set
open scoped Manifold ContDiff

/-- `ℂ × ℝ` has real dimension `3`. -/
theorem finrank_eq_three : Module.finrank ℝ (ℂ × ℝ) = 3 := by
  simp [Module.finrank_prod]

local instance fact_finrank : Fact (Module.finrank ℝ (ℂ × ℝ) = 3) := ⟨finrank_eq_three⟩

section General

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓜 : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold 𝓜 ∞ M] [SecondCountableTopology M]
  [Fact (Module.finrank ℝ E = 3)] {o : ManifoldOrientation 𝓜 M} {P : LinkPattern 𝓜 M}
  {γ : P.Link} {G : Clasper γ}

/-- The link of a replacement has twice as many components as the clasper has edges. -/
theorem card_link (R : G.BasicReplacement o) : Nat.card R.link.ι = 2 * Nat.card G.Edge := by
  show Nat.card (G.Edge × Fin 2) = _
  rw [Nat.card_prod, Nat.card_fin, mul_comm]

/-- The link of a replacement lies in the neighbourhood of the clasper and misses the given
link, so that it stays in the surgered manifold. -/
theorem link_subset_nbhd (R : G.BasicReplacement o) (k : G.Edge × Fin 2) :
    range (R.link.toFun k) ⊆ R.nbhd ∧ Disjoint (range (R.link.toFun k)) (range γ.toFun) := by
  constructor
  · rintro _ ⟨x, rfl⟩
    exact R.nbhd_subset k.1 ⟨BasicClasper.modelClasp.toFun k.2 x, rfl⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    exact R.basic_ne_link k.1 (BasicClasper.modelClasp.toFun k.2 x) y hy.symm

/-- Surgery on a replacement keeps each point outside the neighbourhood of the clasper, and
identifies no two of them. -/
theorem surgery_injective_off_nbhd (R : G.BasicReplacement o) :
    ∃ f : ↥(R.nbhd)ᶜ → R.Surgery, Function.Injective f ∧
      ∀ x : ↥(R.nbhd)ᶜ, ∃ h : (x : M) ∈ R.link.tubeExterior, f x = Quot.mk _ (.inl ⟨x, h⟩) := by
  have hoff : ∀ (x : ↥(R.nbhd)ᶜ) k, (x : M) ∉ range (R.link.toFun k) :=
    fun x k h => x.2 ((link_subset_nbhd R k).1 h)
  refine ⟨fun x => Quot.mk _ (.inl ⟨x,
    FramedLink.SurgerySanity.mem_tubeExterior_of_notMem_range _ (hoff x)⟩), fun x y h => ?_,
    fun x => ⟨_, rfl⟩⟩
  exact Subtype.ext (congrArg Subtype.val
    (Sum.inl.inj (BasicClasper.SurgerySanity.surgered_inl_injective_off _ _ (hoff x) _ h))).symm

end General

/-- The example: there is a clasper with a disk-leaf that meets the link and with a replacement
by basic claspers. -/
theorem exists_replacement_diskLeaf_meets :
    ∃ (o : ManifoldOrientation 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ)) (P : LinkPattern 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ))
      (γ : P.Link) (G : Clasper γ) (_ : G.BasicReplacement o) (c : G.Constituent),
      G.kind c = .diskLeaf ∧ (∃ x, G.target x = c) ∧ ∃ z x, G.piece c z = γ.toFun x := by
  obtain ⟨-, p, hp⟩ := PlaneDiskLeafClasper.isSimpleDiskLeaf
  obtain ⟨⟨z, hz⟩, x, hx⟩ := hp.symm.subset (mem_singleton p)
  exact ⟨_, _, _, _, PlaneDiskLeafReplacement.replacement, (0 : Fin 2), rfl, ⟨((), false), rfl⟩,
    z, x, hz.trans hx.symm⟩

/-- The example: the replacement of the I-shaped clasper is the standard basic clasper, and its
link is the pair of clasped circles. -/
theorem replacement_link (i : Fin 2) (x : Circle × unitInterval × unitInterval) :
    PlaneDiskLeafReplacement.replacement.link.toFun ((), i) x = BasicClasper.claspFun i x ∧
      Nat.card PlaneDiskLeafReplacement.replacement.link.ι = 2 := by
  refine ⟨rfl, ?_⟩
  rw [card_link]
  show 2 * Nat.card Unit = 2
  simp

/-- The framing of the link of the replacement: in each component, the parallel on the top of the
tube bounds a disc that misses the core, so it does not link it, and the core of the second
component pierces the disc of the first in exactly one point. -/
theorem replacement_link_framing :
    (∀ i : Fin 2, ∃ D : ℂ → ℂ × ℝ, Continuous D ∧
      (∀ ζ : Circle, D ζ = PlaneDiskLeafReplacement.replacement.link.toFun ((), i)
        (ζ, 1, ⟨1 / 2, by norm_num, by norm_num⟩)) ∧
      ∀ (w : ℂ) (ζ : Circle), D w ≠ PlaneDiskLeafReplacement.replacement.link.toFun ((), i)
        (ζ, ⟨1 / 2, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩)) ∧
      ∃ D : ℂ → ℂ × ℝ, Continuous D ∧
        (∀ ζ : Circle, D ζ = PlaneDiskLeafReplacement.replacement.link.toFun ((), 0)
          (ζ, ⟨1 / 2, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩)) ∧
        ∃! ζ : Circle, ∃ w : ℂ, ‖w‖ ≤ 1 ∧ D w = PlaneDiskLeafReplacement.replacement.link.toFun
          ((), 1) (ζ, ⟨1 / 2, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩) := by
  refine ⟨fun i => BasicClasper.SurgerySanity.claspFun_parallel_disc i,
    fun w => (BasicClasper.center 0 + (5 / 2 : ℝ) * w, -(3 / 4) * w.im), by fun_prop,
    fun ζ => ?_, ?_⟩
  · show _ = BasicClasper.claspFun 0 _
    refine Prod.ext ?_ ?_ <;> simp [BasicClasper.claspFun] <;> norm_num
  · obtain ⟨ζ, ⟨w, hw, h⟩, hu⟩ := BasicClasper.SurgerySanity.existsUnique_clasp
    exact ⟨ζ, ⟨w, hw, h.symm⟩, fun ζ' ⟨w', hw', h'⟩ => hu ζ' ⟨w', hw', h'.symm⟩⟩

/-- The example: some replacement of a clasper has a link of exactly two components. -/
theorem exists_link_two :
    ∃ (o : ManifoldOrientation 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ)) (P : LinkPattern 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ))
      (γ : P.Link) (G : Clasper γ) (R : G.BasicReplacement o), Nat.card R.link.ι = 2 :=
  ⟨_, _, _, _, PlaneDiskLeafReplacement.replacement, by
    rw [card_link]
    show 2 * Nat.card Unit = 2
    simp⟩

/-- The example: the two strings of the link survive the surgery on the replacement, as the link
lies in the exterior, and the first clasped circle does not. -/
theorem replacement_surgery (x : PlaneDiskLeafClasper.twoPattern.Source) (ζ : Circle) :
    (∃ y : PlaneDiskLeafReplacement.replacement.Surgery,
      ∃ h, y = Quot.mk _ (.inl ⟨PlaneDiskLeafClasper.twoLink.toFun x, h⟩)) ∧
      BasicClasper.claspFun 0 (ζ, ⟨1 / 2, by norm_num, by norm_num⟩,
        ⟨1 / 2, by norm_num, by norm_num⟩) ∉
          PlaneDiskLeafReplacement.replacement.link.tubeExterior :=
  ⟨⟨_, PlaneDiskLeafReplacement.twoLink_mem_tubeExterior x, rfl⟩, fun h =>
    FramedLink.SurgerySanity.center_notMem_squareFrontier
      ((FramedLink.SurgerySanity.toFun_mem_tubeExterior_iff
        PlaneDiskLeafReplacement.replacement.link ((), 0) _).1 h)⟩

/-- The example of a node: some clasper made of a node and three leaves has a replacement by three
basic claspers. -/
theorem exists_replacement_node :
    ∃ (G : Clasper PlaneClasper.link) (c : G.Constituent)
      (R : G.BasicReplacement PlaneClasper.orientation),
      G.kind c = .node ∧ (∀ c' ≠ c, G.kind c' = .leaf) ∧ Nat.card R.link.ι = 6 := by
  refine ⟨_, (0 : Fin 4), ComplementaryLemmas.NodeReplacement.nodeReplacement, rfl, fun c' hc' => ?_, ?_⟩
  · obtain ⟨e, rfl⟩ := Fin.exists_succ_eq.2 hc'
    rfl
  · rw [card_link]
    show 2 * Nat.card (Fin 3) = 6
    rw [Nat.card_fin]

/-- The example of a box: some clasper made of a box and three leaves has a replacement by three
basic claspers. -/
theorem exists_replacement_box :
    ∃ (G : Clasper PlaneClasper.link) (c : G.Constituent)
      (R : G.BasicReplacement PlaneClasper.orientation),
      G.kind c = .box ∧ (∀ c' ≠ c, G.kind c' = .leaf) ∧ Nat.card R.link.ι = 6 := by
  refine ⟨_, (0 : Fin 4), ComplementaryLemmas.BoxReplacement.boxReplacement, rfl, fun c' hc' => ?_, ?_⟩
  · obtain ⟨e, rfl⟩ := Fin.exists_succ_eq.2 hc'
    rfl
  · rw [card_link]
    show 2 * Nat.card (Fin 3) = 6
    rw [Nat.card_fin]

/-- Something that fails: a slab of radius `4` is the neighbourhood of no replacement by standard
basic claspers, whose neighbourhoods have radius `5`. -/
theorem smallSlab_not_replacement :
    ¬ ∃ (o : ManifoldOrientation 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ)) (G : Clasper PlaneClasper.link)
      (R : G.BasicReplacement o), Nonempty G.Edge ∧
        (∀ e p, (R.basic e).toFun p = (p : ℂ × ℝ)) ∧
        R.nbhd = {p | ‖p.1‖ ≤ 4 ∧ |p.2| ≤ 1} := by
  rintro ⟨o, G, R, ⟨e⟩, hb, hN⟩
  let p : BasicClasper.model := ⟨(9 / 2, 0), by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [BasicClasper.center]⟩
  have h : (R.basic e).toFun p ∈ R.nbhd := R.nbhd_subset e ⟨p, rfl⟩
  rw [hb, hN] at h
  have h4 := h.1
  norm_num [p] at h4

/-- The model of the neighbourhood of a node or box is a compact cylinder about the origin. -/
theorem zero_mem_nodeModel : ((0 : ℂ), (0 : ℝ)) ∈ nodeModel := by
  simp [nodeModel]

/-- Each Borromean ring contains both ends of the long axis of its ellipse. -/
theorem axis_mem_borromeanLeaf :
    ((-2 : ℂ), (0 : ℝ)) ∈ borromeanLeaf 0 ∧ ((2 : ℂ), (0 : ℝ)) ∈ borromeanLeaf 0 ∧
      ((-2 * Complex.I : ℂ), (0 : ℝ)) ∈ borromeanLeaf 1 ∧
        ((0 : ℂ), (-2 : ℝ)) ∈ borromeanLeaf 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [borromeanLeaf] <;> norm_num

/-- The three Borromean rings are pairwise disjoint. -/
theorem disjoint_borromeanLeaf (i j : Fin 3) (h : i ≠ j) :
    Disjoint (borromeanLeaf i) (borromeanLeaf j) := by
  rw [Set.disjoint_left]
  intro p hp hq
  fin_cases i <;> fin_cases j <;> simp [borromeanLeaf] at hp hq h ⊢ <;>
    nlinarith [hp.1, hp.2.1, hp.2.2, hq.1, hq.2.1, hq.2.2, sq_nonneg p.1.re, sq_nonneg p.1.im,
      sq_nonneg p.2]

/-- A cyclic change of the three axes carries each ring of a node to the next. -/
theorem image_borromeanLeaf_cycle (i : Fin 3) :
    (fun p : ℂ × ℝ => ((⟨p.2, p.1.re⟩ : ℂ), p.1.im)) '' borromeanLeaf i =
      borromeanLeaf (i + 1) := by
  apply Subset.antisymm
  · rintro _ ⟨p, hp, rfl⟩
    fin_cases i <;> simpa [borromeanLeaf] using hp
  · intro p hp
    refine ⟨(⟨p.1.im, p.2⟩, p.1.re), ?_, by simp⟩
    fin_cases i <;> simpa [borromeanLeaf] using hp

/-- The Borromean pattern: the elliptical disc of the first ring misses the second ring and is
pierced twice, on either side, by the third, whose disc the first ring misses in turn. -/
theorem borromean_pattern :
    (∀ p ∈ borromeanLeaf 1, ¬(p.2 = 0 ∧ p.1.re ^ 2 / 4 + p.1.im ^ 2 < 81 / 100)) ∧
      ((1 / 20 * 18 : ℂ), (0 : ℝ)) ∈ borromeanLeaf 2 ∧
        ((-(1 / 20 * 18) : ℂ), (0 : ℝ)) ∈ borromeanLeaf 2 ∧
          ∀ p ∈ borromeanLeaf 0, ¬(p.1.im = 0 ∧ p.2 ^ 2 / 4 + p.1.re ^ 2 < 81 / 100) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro p ⟨hre, hp, -⟩ ⟨h0, h⟩
    rw [h0] at hp; rw [hre] at h
    nlinarith [sq_nonneg p.1.im]
  · simp [borromeanLeaf]
    norm_num
  · simp [borromeanLeaf]
    norm_num
  · rintro p ⟨h0, hp, -⟩ ⟨him, h⟩
    rw [h0] at h; rw [him] at hp
    nlinarith [sq_nonneg p.1.re]

/-- The first band of a node runs outside the ellipse of the first ring, and reaches the side of
the cylinder. -/
theorem borromeanEdge_zero_outside :
    (∀ p ∈ borromeanEdge 0, 1 ≤ p.1.re ^ 2 / 4 + p.1.im ^ 2) ∧
      ((3 : ℂ), (0 : ℝ)) ∈ borromeanEdge 0 :=
  ⟨fun _ h => h.2.2.2.1, by norm_num [borromeanEdge]⟩

/-- The first ring of a box contains ends of the axes of its projection, the one nearer to the
second ring above the plane of the disc. -/
theorem axes_mem_boxLeaf :
    ((-3 / 2 + Complex.I : ℂ), (-1 / 2 : ℝ)) ∈ boxLeaf 0 ∧
      ((-1 / 2 + Complex.I : ℂ), (1 / 2 : ℝ)) ∈ boxLeaf 0 ∧
        ((-1 + 3 / 2 * Complex.I : ℂ), (0 : ℝ)) ∈ boxLeaf 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [boxLeaf]

/-- The three rings of a box are pairwise disjoint. -/
theorem disjoint_boxLeaf (i j : Fin 3) (h : i ≠ j) : Disjoint (boxLeaf i) (boxLeaf j) := by
  rw [Set.disjoint_left]
  intro p hp hq
  fin_cases i <;> fin_cases j <;> simp [boxLeaf] at hp hq h ⊢ <;>
    nlinarith [hp.1, hp.2.1, hp.2.2, hq.1, hq.2.1, hq.2.2, sq_nonneg p.1.re, sq_nonneg p.1.im,
      sq_nonneg p.2]

/-- **The linking numbers of a box.**  Curves that run once round the output leaf and once round an
input leaf of a box, both anticlockwise seen from above, have the linking number `1`, and no
other. -/
theorem boxLeaf_linkingNumber (i : Fin 2) :
    ∃ A B : ParametrizedKnot,
      (∀ z : Circle, ((⟨A z 0, A z 1⟩ : ℂ), A z 2) ∈ boxLeaf 2 ∧ A z 0 = 2 * (z : ℂ).re ∧
        A z 1 = (z : ℂ).im) ∧
      (∀ z : Circle, ((⟨B z 0, B z 1⟩ : ℂ), B z 2) ∈ boxLeaf i.castSucc ∧
        B z 0 = ![-1, 1] i + 1 / 2 * (z : ℂ).re ∧ B z 1 = 1 + 1 / 2 * (z : ℂ).im) ∧
      ∀ n : ℤ, A.IsLinkingNumber B n ↔ n = 1 := by
  obtain ⟨A, B, hA, hB⟩ := ComplementaryLemmas.BoxLinking.exists_boxLeaf i
  have h := ComplementaryLemmas.BoxLinking.isLinkingNumber_boxLeaf i one_pos (by norm_num) hA hB
  refine ⟨A, B, fun z => ⟨(hA z).1, ?_, ?_⟩, hB, fun n =>
    ⟨fun hn => MeridianCurves.isLinkingNumber_unique _ _ n _ hn h, fun hn => hn ▸ h⟩⟩
  · rw [(hA z).2.1, mul_one]
  · rw [(hA z).2.2, one_mul]

/-- The first input band of a box is flat near the side of the cylinder, where it contains its
middle line. -/
theorem boxEdge_zero_flat :
    (∀ p ∈ boxEdge 0, 5 / 2 ≤ p.1.im → p.2 = 0) ∧
      ((-1 + 11 / 4 * Complex.I : ℂ), (0 : ℝ)) ∈ boxEdge 0 := by
  refine ⟨?_, ?_⟩
  · rintro p ⟨-, ⟨-, -, h, -⟩ | ⟨-, h, hz⟩ | ⟨hz, -⟩⟩ hp
    · linarith
    · rw [hz]
      rw [le_antisymm h hp]
      ring
    · exact hz
  · have h : ‖(-1 + 11 / 4 * Complex.I : ℂ)‖ ≤ 3 := by
      rw [Complex.norm_def, Real.sqrt_le_left (by norm_num), Complex.normSq_apply]
      norm_num
    refine ⟨?_, Or.inr (Or.inr ⟨rfl, ?_, h⟩)⟩ <;> norm_num

end Clasper.ReplacementSanity

end
