import Canon.Topology.Knot.Clasper.Move
import Canon.Topology.Knot.Clasper.BandKit
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section

open Set unitInterval CategoryTheory MonoidalCategory Topology
open scoped Manifold ContDiff

local notation "½" => (⟨1 / 2, by norm_num, by norm_num⟩ : I)

namespace ClasperDiagram

/-- The sorts of ends that a clasper diagram has on the top and on the bottom side: ends of edges
of the clasper and ends of strands of a link. -/
inductive EndKind
  | edge | strand
  deriving DecidableEq

/-- The unit cube, in which clasper diagrams lie. -/
def cube : Set (ℝ × ℝ × ℝ) := Icc 0 1

/-- The `i`-th of `n` arcs side by side at the height `z`, half way between front and back. -/
def endArc (n : ℕ) (z : ℝ) (i : ℕ) (t : I) : ℝ × ℝ × ℝ := (((i : ℝ) + 1 / 4 + t / 2) / n, 1 / 2, z)

end ClasperDiagram

open ClasperDiagram in
/-- A clasper diagram with the ends `a` on the top side and `b` on the bottom side of the unit cube:
a surface made of leaves, disk-leaves, nodes, boxes and bands.  Some of the bands end in the arcs
`endArc` on the two sides, near which the surface is vertical.

The bands of the clasper, its edges, may carry half twists.  So a band reaches an arc on the top or
bottom side in either direction, and a single edge from top to bottom with one half twist is a
diagram.  The other bands are strands of a link.  They run from the top to the bottom side and may
cross disk-leaves.  Each line along the band then crosses the disk transversely: the two have no
tangent direction in common.

See more: habiro-claspers p.62, habiro-claspers p.64
Convention: the source draws diagrams in a square; here they are the surfaces in the cube that these represent.  A link consists of framed strands from the top to the bottom side, and whole edges may close up. -/
structure ClasperDiagram (a b : List ClasperDiagram.EndKind) where
  Constituent : Type
  [fintypeConstituent : Fintype Constituent]
  kind : Constituent → Clasper.ConstituentKind
  Edge : Type
  [fintypeEdge : Fintype Edge]
  sort : Edge → EndKind
  target : Edge × Bool → Constituent ⊕ (Fin a.length ⊕ Fin b.length)
  piece : ∀ c, C((kind c).model, ℝ × ℝ × ℝ)
  piece_tame : ∀ c, ∃ T : C((kind c).model × I, ℝ × ℝ × ℝ), Function.Injective T ∧
    ∀ z, T (z, ½) = piece c z
  piece_smooth : ∀ c, ∃ U : Set ℂ, IsOpen U ∧ (kind c).model ⊆ U ∧ ∃ g : ℂ → ℝ × ℝ × ℝ,
    ContDiffOn ℝ ∞ g U ∧ (∀ z ∈ (kind c).model, Function.Injective (fderiv ℝ g z)) ∧
      ∀ z, piece c z = g z
  band : Edge → EmbeddedBand 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)
  piece_injective : Function.Injective fun x : Σ c, (kind c).model => piece x.1 x.2
  band_injective : Function.Injective fun x : Edge × I × I => (band x.1).toFun x.2
  piece_mem : ∀ c z, piece c z ∈ interior cube
  band_mem : ∀ e p, (band e).toFun p ∈ cube ∧
    ((p.1 : ℝ) ∈ Ioo 0 1 → (band e).toFun p ∈ interior cube)
  end_mem : ∀ e s t c, target (e, s) = .inl c → ∃ z : (kind c).model, ‖(z : ℂ)‖ = 1 ∧
    piece c z = (band e).toFun (if s then 1 else 0, t)
  free_end : ∀ e s i, target (e, s) = .inr i → Sum.elim a.get b.get i = sort e ∧
    ∃ r : Bool, (sort e = .strand → (r ↔ s = i.isLeft)) ∧ ∀ t,
      (band e).toFun (if s then 1 else 0, t) =
        Sum.elim (fun i : Fin _ => endArc a.length 1 i) (fun j : Fin _ => endArc b.length 0 j) i
          (if r then σ t else t)
  ends_unique : ∀ i, ∃! x, target x = .inr i
  strand_ends : ∀ e, sort e = .strand →
    (∃ i, target (e, false) = .inr (.inl i)) ∧ ∃ j, target (e, true) = .inr (.inr j)
  band_meets : ∀ e p c z, (band e).toFun p = piece c z → if sort e = .edge then
    p.1 = 0 ∧ target (e, false) = .inl c ∨ p.1 = 1 ∧ target (e, true) = .inl c
    else kind c = .diskLeaf ∧ ‖(z : ℂ)‖ < 1 ∧
      tangentConeAt ℝ (range fun s => (band e).toFun (s, p.2)) (piece c z) ∩
        tangentConeAt ℝ (range (piece c)) (piece c z) ⊆ {0}
  card_ends : ∀ c, Nat.card {x // target x = .inl c} = (kind c).ends
  output : {c // kind c = .box} → Edge × Bool
  target_output : ∀ c, target (output c) = .inl c.1
  Loop : Type := Empty
  [fintypeLoop : Fintype Loop]
  loopBand : Loop → Bool → EmbeddedBand 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) := by intro l; cases l
  loop_closes : ∀ l, (∀ t, (loopBand l false).toFun (1, t) = (loopBand l true).toFun (0, t)) ∧
    ((∀ t, (loopBand l true).toFun (1, t) = (loopBand l false).toFun (0, t)) ∨
      ∀ t, (loopBand l true).toFun (1, t) = (loopBand l false).toFun (0, σ t)) := by
    intro l; cases l
  loop_meets : ∀ l i p l' i' q, (loopBand l i).toFun p = (loopBand l' i').toFun q →
    l = l' ∧ (i = i' ∨ (p.1 : ℝ) + q.1 = 1 ∧ ((p.1 : ℝ) = 0 ∨ (p.1 : ℝ) = 1)) := by
    intro l; cases l
  loop_mem : ∀ l i p, (loopBand l i).toFun p ∈ interior cube := by intro l; cases l
  loop_disjoint : ∀ l i p,
    (loopBand l i).toFun p ∉ (⋃ e, range (band e).toFun) ∪ ⋃ c, range (piece c) := by
    intro l; cases l
  vertical : ∃ ε > 0,
    (∀ e p, 1 - ε < ((band e).toFun p).2.2 → ∃ s, (band e).toFun (s, p.2) =
      (((band e).toFun p).1, ((band e).toFun p).2.1, 1)) ∧
    (∀ e p, ((band e).toFun p).2.2 < ε → ∃ s, (band e).toFun (s, p.2) =
      (((band e).toFun p).1, ((band e).toFun p).2.1, 0)) ∧
    (∀ c z, (piece c z).2.2 ∈ Icc ε (1 - ε)) ∧
    ∀ l i p, ((loopBand l i).toFun p).2.2 ∈ Icc ε (1 - ε)

attribute [instance] ClasperDiagram.fintypeConstituent ClasperDiagram.fintypeEdge
  ClasperDiagram.fintypeLoop

namespace ClasperDiagram

variable {a b c a' b' : List EndKind}

inductive Part
  | constituent (k : Clasper.ConstituentKind) | band (s : EndKind) | output

def part (D : ClasperDiagram a b) : Part → Set (ℝ × ℝ × ℝ)
  | .constituent k => ⋃ (c) (_ : D.kind c = k), range (D.piece c)
  | .band s => (⋃ (e) (_ : D.sort e = s), range (D.band e).toFun) ∪
      ⋃ (l) (i) (_ : s = .edge), range (D.loopBand l i).toFun
  | .output => ⋃ c, range fun t : I =>
      (D.band (D.output c).1).toFun (if (D.output c).2 then 1 else 0, t)

def Equivalent (D D' : ClasperDiagram a b) : Prop :=
  ∃ φ : C(I × (ℝ × ℝ × ℝ), ℝ × ℝ × ℝ), (∀ t, ∃ e : (ℝ × ℝ × ℝ) ≃ₜ _, ∀ p, e p = φ (t, p)) ∧
    (∀ p, φ (0, p) = p) ∧ (∀ t p, p ∉ interior cube → φ (t, p) = p) ∧
    ∀ q, (fun p => φ (1, p)) '' D.part q = D'.part q

abbrev Class (a b : List EndKind) : Type 1 := Quot (@Equivalent a b)

def IsPasting (D : ClasperDiagram a b) (D' : ClasperDiagram b c) (P : ClasperDiagram a c) : Prop :=
  ∀ q, P.part q = (fun p => (p.1, p.2.1, (1 + p.2.2) / 2)) '' D.part q ∪
    (fun p => (p.1, p.2.1, p.2.2 / 2)) '' D'.part q

def IsJuxtaposition (D : ClasperDiagram a b) (D' : ClasperDiagram a' b')
    (P : ClasperDiagram (a ++ a') (b ++ b')) : Prop :=
  ∃ f g : C(ℝ × ℝ, ℝ), (∀ z, StrictMono (fun x => f (x, z)) ∧ StrictMono fun x => g (x, z)) ∧
    (∀ z ∈ Icc (0 : ℝ) 1, 0 ≤ f (0, z) ∧ f (1, z) < g (0, z) ∧ g (1, z) ≤ 1) ∧
    (∀ (i : Fin a.length) t, f ((endArc a.length 1 i t).1, 1) = (endArc (a ++ a').length 1 i t).1) ∧
    (∀ (i : Fin b.length) t, f ((endArc b.length 0 i t).1, 0) = (endArc (b ++ b').length 0 i t).1) ∧
    (∀ (i : Fin a'.length) t, g ((endArc a'.length 1 i t).1, 1) =
      (endArc (a ++ a').length 1 (a.length + (i : ℕ)) t).1) ∧
    (∀ (i : Fin b'.length) t, g ((endArc b'.length 0 i t).1, 0) =
      (endArc (b ++ b').length 0 (b.length + (i : ℕ)) t).1) ∧
    ∀ q, P.part q = (fun p => (f (p.1, p.2.2), p.2.1, p.2.2)) '' D.part q ∪
      (fun p => (g (p.1, p.2.2), p.2.1, p.2.2)) '' D'.part q

def IsStraight {V : Type*} [AddCommGroup V] [Module ℝ V] (h : I × I → V) : Prop :=
  ∃ u v : I → V, ∀ p, h p = (1 - (p.1 : ℝ)) • u p.2 + (p.1 : ℝ) • v p.2

def IsVertical (D : ClasperDiagram a a) : Prop :=
  IsEmpty D.Constituent ∧ IsEmpty D.Loop ∧ ∀ e, IsStraight (D.band e).toFun ∧
    ∃ i, D.target (e, false) = .inr (.inl i) ∧ D.target (e, true) = .inr (.inr i)

/-- The diagram is the positive crossing of two parallel families of bands without half twists: the
bands of `a` shift to the right behind those of `b`, which shift to the left. -/
def IsCrossing (D : ClasperDiagram (a ++ b) (b ++ a)) : Prop :=
  IsEmpty D.Constituent ∧ IsEmpty D.Loop ∧ ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧ ∀ e,
    (∃ u v : I → ℝ × ℝ, (∀ t t', (v t).1 - (u t).1 = (v t').1 - (u t').1) ∧ ∀ p,
      (1 - δ ≤ ((D.band e).toFun p).2.2 → (((D.band e).toFun p).1, ((D.band e).toFun p).2.1) =
        u p.2) ∧
      (((D.band e).toFun p).2.2 ≤ δ → (((D.band e).toFun p).1, ((D.band e).toFun p).2.1) =
        v p.2) ∧
      (((D.band e).toFun p).2.2 ∈ Icc δ (1 - δ) → ((D.band e).toFun p).1 = (u p.2).1 +
        Real.smoothTransition ((1 - δ - ((D.band e).toFun p).2.2) / (1 - 2 * δ)) *
          ((v p.2).1 - (u p.2).1))) ∧
    ∃ i j, D.target (e, false) = .inr (.inl i) ∧
      D.target (e, true) = .inr (.inr j) ∧ ((i : ℕ) < a.length ∧ (j : ℕ) = b.length + i ∧
        (∀ p, 1 / 2 ≤ ((D.band e).toFun p).2.1) ∨ (i : ℕ) = a.length + j ∧
        ∀ p, ((D.band e).toFun p).2.1 ≤ 1 / 2)

def halfTurn (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (p.1, 1 - p.2.1, 1 - p.2.2)

def swapEnd {κ : Type} : κ ⊕ (Fin a.length ⊕ Fin b.length) → κ ⊕ (Fin b.length ⊕ Fin a.length) :=
  Sum.map id Sum.swap

def leafDisk (w : ℂ) : ℝ × ℝ × ℝ := (1 / 2 + 2 / 5 * w.re, 1 / 2 + 1 / 5 * w.im, 1 / 2)

def heightStep (s : ℝ) : ℝ := Real.smoothTransition (2 * s - 1 / 2)

def throughX (n k : ℕ) (s t : ℝ) : ℝ :=
  1 / 2 + ((1 - heightStep s) * ((k + 1 + (1 / 4 + t / 2)) / (n + 1)) +
    heightStep s * ((k + (1 / 4 + t / 2)) / n) - 1 / 2) *
      (1 - 3 * heightStep s * (1 - heightStep s))

def leafEnd (t : ℝ) : ℂ :=
  ((t - 1 / 2) / 2 : ℝ) + (Real.sqrt (1 - ((t - 1 / 2) / 2) ^ 2) : ℝ) * Complex.I

def edgeX (n : ℕ) (s t : ℝ) : ℝ :=
  (1 - heightStep s) * ((1 / 4 + t / 2) / (n + 1)) +
    heightStep s * (1 / 2 + 2 / 5 * ((t - 1 / 2) / 2))

def edgeY (s t : ℝ) : ℝ := 1 / 2 + s * (1 / 5 * Real.sqrt (1 - ((t - 1 / 2) / 2) ^ 2))

private theorem halfTurn_halfTurn (p : ℝ × ℝ × ℝ) : halfTurn (halfTurn p) = p := by
  simp only [halfTurn, sub_sub_cancel]

private theorem halfTurn_injective : Function.Injective halfTurn := fun p q h => by
  rw [← halfTurn_halfTurn p, h, halfTurn_halfTurn]

private theorem continuous_halfTurn : Continuous halfTurn := by unfold halfTurn; fun_prop

theorem contDiff_halfTurn : ContDiff ℝ ∞ halfTurn := by unfold halfTurn; fun_prop

private theorem halfTurn_preimage_cube : halfTurn ⁻¹' cube = cube := by
  ext ⟨x, y, z⟩
  simp only [cube, mem_preimage, mem_Icc, halfTurn, Prod.le_def, Prod.fst_zero, Prod.snd_zero,
    Prod.fst_one, Prod.snd_one]
  constructor <;> rintro ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ <;>
    exact ⟨⟨h1, by linarith, by linarith⟩, h4, by linarith, by linarith⟩

private theorem halfTurn_mem_cube {p : ℝ × ℝ × ℝ} (h : p ∈ cube) : halfTurn p ∈ cube := by
  rw [← halfTurn_preimage_cube] at h; exact h

private theorem halfTurn_mem_interior {p : ℝ × ℝ × ℝ} (h : p ∈ interior cube) :
    halfTurn p ∈ interior cube := by
  have h' : halfTurn p ∈ halfTurn ⁻¹' interior cube := by
    rw [mem_preimage, halfTurn_halfTurn]; exact h
  rw [← halfTurn_preimage_cube]
  exact preimage_interior_subset_interior_preimage continuous_halfTurn h'

private theorem halfTurn_endArc (n : ℕ) (z : ℝ) (i : ℕ) (t : I) :
    halfTurn (endArc n z i t) = endArc n (1 - z) i t := by
  unfold halfTurn endArc; ext <;> norm_num

private theorem swapEnd_eq_inl {κ : Type} {y : κ ⊕ (Fin a.length ⊕ Fin b.length)} {c : κ} :
    swapEnd y = .inl c ↔ y = .inl c := by
  rcases y with y | y | y <;> simp only [swapEnd, Sum.map_inl, Sum.map_inr, id_eq, Sum.inl.injEq,
    Sum.swap_inl, Sum.swap_inr, reduceCtorEq]

private theorem swapEnd_eq_inr {κ : Type} {y : κ ⊕ (Fin a.length ⊕ Fin b.length)} {i} :
    swapEnd y = .inr i ↔ y = .inr i.swap := by
  rcases y with y | y | y <;> rcases i with i | i <;> simp only [swapEnd, Sum.map_inl, Sum.map_inr,
    id_eq, Sum.swap_inl, Sum.swap_inr, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq]

private theorem symm_ite_one_zero (s : Bool) : σ (if s then 1 else 0) = if !s then 1 else 0 := by
  cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, symm_zero, symm_one, Bool.not_false,
    Bool.not_true]

theorem mem_interior_cube_of_mem_Ioo {x y z : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1)
    (hz : z ∈ Ioo (0 : ℝ) 1) : (x, y, z) ∈ interior cube := by
  refine interior_maximal (t := Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) ?_
    (isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)) ⟨hx, hy, hz⟩
  rintro ⟨a, b, c⟩ ⟨ha, hb, hc⟩
  exact ⟨⟨ha.1.le, hb.1.le, hc.1.le⟩, ⟨ha.2.le, hb.2.le, hc.2.le⟩⟩

theorem mem_cube_of_mem_Icc {x y z : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hz : z ∈ Icc (0 : ℝ) 1) : (x, y, z) ∈ cube :=
  ⟨⟨hx.1, hy.1, hz.1⟩, ⟨hx.2, hy.2, hz.2⟩⟩

section leafPicture

variable {n k k' : ℕ} {s t t' : ℝ}

theorem heightStep_mem (s : ℝ) : heightStep s ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem heightStep_of_le (hs : s ≤ 1 / 4) : heightStep s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem heightStep_of_ge (hs : 3 / 4 ≤ s) : heightStep s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem heightStep_zero : heightStep 0 = 0 := heightStep_of_le (by norm_num)

theorem heightStep_one : heightStep 1 = 1 := heightStep_of_ge (by norm_num)

theorem heightStep_half : heightStep (1 / 2) = 1 / 2 := by
  have h : (2 : ℝ) * (1 / 2) - 1 / 2 = 1 / 2 := by norm_num
  have h' : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hp := expNegInvGlue.pos_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
  rw [heightStep, h, Real.smoothTransition, h']
  field_simp
  ring

theorem contDiff_heightStep : ContDiff ℝ ∞ heightStep :=
  (Real.smoothTransition.contDiff (n := ⊤)).comp (by fun_prop)

private theorem leafEnd_root_pos (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < Real.sqrt (1 - ((t - 1 / 2) / 2) ^ 2) :=
  Real.sqrt_pos.2 (by nlinarith [ht.1, ht.2])

private theorem leafEnd_re : (leafEnd t).re = (t - 1 / 2) / 2 := by
  simp only [leafEnd, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_self, add_zero]

private theorem leafEnd_im : (leafEnd t).im = Real.sqrt (1 - ((t - 1 / 2) / 2) ^ 2) := by
  simp only [leafEnd, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero]

private theorem norm_leafEnd (ht : t ∈ Icc (0 : ℝ) 1) : ‖leafEnd t‖ = 1 := by
  have h := Complex.sq_norm (leafEnd t)
  rw [Complex.normSq_apply, leafEnd_re, leafEnd_im,
    Real.mul_self_sqrt (by nlinarith [ht.1, ht.2])] at h
  nlinarith [norm_nonneg (leafEnd t)]

private theorem convex_comb_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hs : s ∈ Icc (0 : ℝ) 1) :
    0 < (1 - s) * x + s * y := by
  rcases le_total x y with h | h <;> nlinarith [hs.1, hs.2]

private theorem squeeze_pos : 0 < 1 - 3 * s * (1 - s) := by nlinarith [sq_nonneg (s - 1 / 2)]

private theorem throughA_mem (hk : k < n) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < (k + 1 + (1 / 4 + t / 2)) / ((n : ℝ) + 1) ∧
      (k + 1 + (1 / 4 + t / 2)) / ((n : ℝ) + 1) < 1 := by
  have hk' : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
  have hn : (0 : ℝ) < n + 1 := by positivity
  refine ⟨div_pos (by linarith [ht.1, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) hn, ?_⟩
  rw [div_lt_one hn]; linarith [ht.2]

private theorem throughB_mem (hk : k < n) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < (k + (1 / 4 + t / 2)) / (n : ℝ) ∧ (k + (1 / 4 + t / 2)) / (n : ℝ) < 1 := by
  have hk' : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
  have hn : (0 : ℝ) < n := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  refine ⟨div_pos (by linarith [ht.1, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) hn, ?_⟩
  rw [div_lt_one hn]; linarith [ht.2]

theorem throughX_mem (hk : k < n) (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    |throughX n k s t - 1 / 2| < 1 / 2 * (1 - 3 * heightStep s * (1 - heightStep s)) := by
  have _ := hs
  obtain ⟨a0, a1⟩ := throughA_mem hk ht
  obtain ⟨b0, b1⟩ := throughB_mem hk ht
  set A := (k + 1 + (1 / 4 + t / 2)) / ((n : ℝ) + 1)
  set B := (k + (1 / 4 + t / 2)) / (n : ℝ)
  have hr := heightStep_mem s
  have hf : 0 < 1 - 3 * heightStep s * (1 - heightStep s) := squeeze_pos
  have c1 := convex_comb_pos a0 b0 hr
  have c2 := convex_comb_pos (sub_pos.2 a1) (sub_pos.2 b1) hr
  have hm : |(1 - heightStep s) * A + heightStep s * B - 1 / 2| < 1 / 2 :=
    abs_lt.2 ⟨by linarith, by linarith⟩
  have : throughX n k s t - 1 / 2 = ((1 - heightStep s) * A + heightStep s * B - 1 / 2) *
      (1 - 3 * heightStep s * (1 - heightStep s)) := by
    simp only [throughX, A, B]; ring
  rw [this, abs_mul, abs_of_pos hf]
  exact mul_lt_mul_of_pos_right hm hf

private theorem throughX_mem_Ioo (hk : k < n) (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    throughX n k s t ∈ Ioo (0 : ℝ) 1 := by
  have h := throughX_mem hk hs ht
  have hr := heightStep_mem s
  have hf : 1 - 3 * heightStep s * (1 - heightStep s) ≤ 1 := by nlinarith [hr.1, hr.2]
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  exact ⟨by linarith, by linarith⟩

private theorem throughX_inj (hk : k < n) (hk2 : k' < n) (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1)
    (h : throughX n k s t = throughX n k' s t') : k = k' ∧ t = t' := by
  have _ := hs
  have hs := heightStep_mem s
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.zero_lt_of_lt hk)
  have hf : 0 < 1 - 3 * heightStep s * (1 - heightStep s) := squeeze_pos
  have hα : 0 < (1 - heightStep s) / ((n : ℝ) + 1) + heightStep s / n := by
    have h1 : heightStep s / ((n : ℝ) + 1) ≤ heightStep s / n :=
      div_le_div_of_nonneg_left hs.1 (by linarith) (by linarith)
    have h2 : (1 - heightStep s) / ((n : ℝ) + 1) + heightStep s / ((n : ℝ) + 1) =
        1 / ((n : ℝ) + 1) := by
      field_simp; ring
    have h3 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have key : ((1 - heightStep s) / ((n : ℝ) + 1) + heightStep s / n) *
      ((k + t / 2) - (k' + t' / 2)) = 0 := by
    have h' : (throughX n k s t - throughX n k' s t') =
        ((1 - heightStep s) / ((n : ℝ) + 1) + heightStep s / n) *
        ((k + t / 2) - (k' + t' / 2)) * (1 - 3 * heightStep s * (1 - heightStep s)) := by
      simp only [throughX]; ring
    rw [h, sub_self] at h'
    exact (mul_eq_zero.1 h'.symm).resolve_right hf.ne'
  have key' := (mul_eq_zero.1 key).resolve_left hα.ne'
  have hkk : k = k' := by
    rcases lt_trichotomy k k' with hl | hl | hl
    · have : (k : ℝ) + 1 ≤ k' := by exact_mod_cast hl
      linarith [ht.1, ht.2, ht'.1, ht'.2]
    · exact hl
    · have : (k' : ℝ) + 1 ≤ k := by exact_mod_cast hl
      linarith [ht.1, ht.2, ht'.1, ht'.2]
  subst hkk
  exact ⟨rfl, by linarith⟩

private theorem edgeX_inj (hs : s ∈ Icc (0 : ℝ) 1) (h : edgeX n s t = edgeX n s t') : t = t' := by
  have _ := hs
  have hs := heightStep_mem s
  have hc : 0 < (1 - heightStep s) / (2 * ((n : ℝ) + 1)) + heightStep s / 5 := by
    rcases eq_or_lt_of_le hs.2 with h1 | h1
    · rw [h1]; norm_num
    · have : 0 < (1 - heightStep s) / (2 * ((n : ℝ) + 1)) := div_pos (by linarith) (by positivity)
      linarith [hs.1]
  have h' : edgeX n s t - edgeX n s t' =
      ((1 - heightStep s) / (2 * ((n : ℝ) + 1)) + heightStep s / 5) * (t - t') := by
    simp only [edgeX]; field_simp; ring
  rw [h, sub_self] at h'
  linarith [(mul_eq_zero.1 h'.symm).resolve_left hc.ne']

theorem contDiff_throughPlane (n k : ℕ) :
    ContDiff ℝ ∞ (fun q : ℝ × ℝ => (throughX n k q.1 q.2, (1 : ℝ) / 2, 1 - q.1)) := by
  have h := contDiff_heightStep
  unfold throughX
  fun_prop

theorem throughPlane_fderiv_injective (hk : k < n) (p : I × I) :
    Function.Injective (fderiv ℝ (fun q : ℝ × ℝ => (throughX n k q.1 q.2, (1 : ℝ) / 2, 1 - q.1))
      (SmoothBandKit.squareIncl p)) := by
  refine SmoothBandKit.fderiv_injective_of_height _ _
    ((contDiff_throughPlane n k).differentiable (by simp) _) (-1) 1 (by norm_num)
    (fun q => by dsimp only; ring) (throughX n k p.1 1 - throughX n k p.1 0) ?_ ?_
  · intro h
    have := (throughX_inj hk hk p.1.2 ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
      (sub_eq_zero.1 h)).2
    norm_num at this
  · exact SmoothBandKit.hasDerivAt_of_affine (fun t => throughX n k p.1 t)
      (fun t => by simp only [throughX]; ring) _

theorem contDiffAt_edgePlane (n : ℕ) (p : I × I) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => (edgeX n q.1 q.2, edgeY (heightStep q.1) q.2, 1 - q.1 / 2))
      (SmoothBandKit.squareIncl p) := by
  have h := contDiff_heightStep
  have hpos : (0 : ℝ) < 1 - (((p.2 : ℝ) - 1 / 2) / 2) ^ 2 := by nlinarith [p.2.2.1, p.2.2.2]
  have hsq : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => Real.sqrt (1 - ((q.2 - 1 / 2) / 2) ^ 2))
      (SmoothBandKit.squareIncl p) := ContDiffAt.sqrt (by fun_prop) hpos.ne'
  have hx : ContDiff ℝ ∞ (fun q : ℝ × ℝ => edgeX n q.1 q.2) := by unfold edgeX; fun_prop
  have hy : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => edgeY (heightStep q.1) q.2)
      (SmoothBandKit.squareIncl p) := by
    unfold edgeY; fun_prop
  exact hx.contDiffAt.prodMk (hy.prodMk (by fun_prop))

theorem edgePlane_fderiv_injective (n : ℕ) (p : I × I) :
    Function.Injective (fderiv ℝ
      (fun q : ℝ × ℝ => (edgeX n q.1 q.2, edgeY (heightStep q.1) q.2, 1 - q.1 / 2))
      (SmoothBandKit.squareIncl p)) := by
  refine SmoothBandKit.fderiv_injective_of_height _ _
    ((contDiffAt_edgePlane n p).differentiableAt (by simp)) (-1 / 2) 1 (by norm_num)
    (fun q => by dsimp only; ring) (edgeX n p.1 1 - edgeX n p.1 0) ?_ ?_
  · intro h
    have := edgeX_inj p.1.2 (sub_eq_zero.1 h)
    norm_num at this
  · exact SmoothBandKit.hasDerivAt_of_affine (fun t => edgeX n p.1 t)
      (fun t => by simp only [edgeX]; ring) _

end leafPicture

def halfTurnHomeomorph : (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ) where
  toFun := halfTurn
  invFun := halfTurn
  left_inv := halfTurn_halfTurn
  right_inv := halfTurn_halfTurn
  continuous_toFun := continuous_halfTurn
  continuous_invFun := continuous_halfTurn

def halfTurnMap : C(ℝ × ℝ × ℝ, ℝ × ℝ × ℝ) := ⟨halfTurn, continuous_halfTurn⟩

def halfTurnBand (β : EmbeddedBand 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)) :
    EmbeddedBand 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) :=
  SmoothBandKit.mapInvolution halfTurn contDiff_halfTurn halfTurn_halfTurn β

def rotate (D : ClasperDiagram a b) : ClasperDiagram b a where
  Constituent := D.Constituent
  kind := D.kind
  Edge := D.Edge
  sort := D.sort
  target x := swapEnd (D.target (x.1, !x.2))
  piece c := halfTurnMap.comp (D.piece c)
  piece_tame c := by
    obtain ⟨T, hT, hT'⟩ := D.piece_tame c
    exact ⟨halfTurnMap.comp T, halfTurn_injective.comp hT, fun z => congrArg halfTurn (hT' z)⟩
  piece_smooth c := by
    obtain ⟨U, hU, hsub, g, hg, hd, hpg⟩ := D.piece_smooth c
    refine ⟨U, hU, hsub, halfTurn ∘ g, contDiff_halfTurn.comp_contDiffOn hg, fun z hz => ?_,
      fun z => congrArg halfTurn (hpg z)⟩
    have hgz : DifferentiableAt ℝ g z :=
      (hg.contDiffAt (hU.mem_nhds (hsub hz))).differentiableAt (by simp)
    rw [fderiv_comp z (contDiff_halfTurn.differentiable (by simp) _) hgz]
    exact (SmoothBandKit.fderiv_injective_of_involution halfTurn contDiff_halfTurn
      halfTurn_halfTurn _).comp (hd z hz)
  band e := halfTurnBand (SmoothBandKit.reverse (D.band e))
  piece_injective := by
    rintro ⟨c, z⟩ ⟨c', z'⟩ h
    exact D.piece_injective (halfTurn_injective h)
  band_injective := by
    rintro ⟨e, s, t⟩ ⟨e', s', t'⟩ h
    have h' := @D.band_injective (e, σ s, t) (e', σ s', t') (halfTurn_injective h)
    simp only [Prod.mk.injEq, symm_inj] at h'
    obtain ⟨rfl, rfl, rfl⟩ := h'
    rfl
  piece_mem c z := halfTurn_mem_interior (D.piece_mem c z)
  band_mem e p := by
    obtain ⟨h1, h2⟩ := D.band_mem e (σ p.1, p.2)
    refine ⟨halfTurn_mem_cube h1, fun hp => halfTurn_mem_interior (h2 ?_)⟩
    simp only [coe_symm_eq, mem_Ioo] at hp ⊢
    constructor <;> linarith [hp.1, hp.2]
  end_mem e s t c h := by
    obtain ⟨z, hz, hz'⟩ := D.end_mem e (!s) t c (swapEnd_eq_inl.1 h)
    refine ⟨z, hz, ?_⟩
    show halfTurn (D.piece c z) = halfTurn ((D.band e).toFun (σ (if s then 1 else 0), t))
    rw [hz', symm_ite_one_zero]
  free_end e s i h := by
    obtain ⟨h1, r, hr, h2⟩ := D.free_end e (!s) _ (swapEnd_eq_inr.1 h)
    refine ⟨?_, r, fun he => (hr he).trans ?_, fun t => ?_⟩
    · rcases i with i | i <;> simpa only [Sum.elim_inl, Sum.elim_inr, List.get_eq_getElem,
        Sum.swap_inl, Sum.swap_inr] using h1
    · rcases i with i | i <;> cases s <;> simp only [Sum.swap_inl, Sum.swap_inr, Sum.isLeft_inl,
        Sum.isLeft_inr, Bool.not_false, Bool.not_true, Bool.true_eq_false, Bool.false_eq_true]
    · show halfTurn ((D.band e).toFun (σ (if s then 1 else 0), t)) = _
      rw [symm_ite_one_zero, h2 t]
      rcases i with i | i <;> simp only [Sum.swap_inl, Sum.swap_inr, Sum.elim_inl,
        Sum.elim_inr, halfTurn_endArc, sub_zero, sub_self]
  ends_unique i := by
    obtain ⟨x, hx, hu⟩ := D.ends_unique i.swap
    refine ⟨(x.1, !x.2), ?_, fun y hy => ?_⟩
    · show swapEnd _ = _
      rw [Bool.not_not, hx, swapEnd_eq_inr]
    · have := hu _ (swapEnd_eq_inr.1 hy)
      rw [← this, Bool.not_not]
  strand_ends e h := by
    obtain ⟨⟨i, hi⟩, j, hj⟩ := D.strand_ends e h
    exact ⟨⟨j, by show swapEnd _ = _; rw [Bool.not_false, hj]; rfl⟩,
      i, by show swapEnd _ = _; rw [Bool.not_true, hi]; rfl⟩
  band_meets e p c z h := by
    have h' := D.band_meets e (σ p.1, p.2) c z (halfTurn_injective h)
    by_cases hs : D.sort e = .edge
    · rw [if_pos hs] at h' ⊢
      rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine Or.inr ⟨by rw [← symm_symm p.1, show σ p.1 = 0 from h1, symm_zero], ?_⟩
        show swapEnd _ = _; rw [Bool.not_true, h2]; rfl
      · refine Or.inl ⟨by rw [← symm_symm p.1, show σ p.1 = 1 from h1, symm_one], ?_⟩
        show swapEnd _ = _; rw [Bool.not_false, h2]; rfl
    · rw [if_neg hs] at h' ⊢
      obtain ⟨h1, h2, h3⟩ := h'
      refine ⟨h1, h2, fun v ⟨hv, hv'⟩ => ?_⟩
      have hd := (contDiff_halfTurn.differentiable (by simp) (halfTurn (D.piece c z))).hasFDerivAt
      have key {S T : Set (ℝ × ℝ × ℝ)} (hS : ∀ x ∈ S, halfTurn x ∈ T)
          (h : v ∈ tangentConeAt ℝ S (halfTurn (D.piece c z))) :
          fderiv ℝ halfTurn (halfTurn (D.piece c z)) v ∈ tangentConeAt ℝ T (D.piece c z) := by
        have := tangentConeAt_mono (image_subset_iff.2 hS) (hd.hasFDerivWithinAt.mapsTo_tangent_cone h)
        rwa [halfTurn_halfTurn] at this
      refine SmoothBandKit.fderiv_injective_of_involution halfTurn contDiff_halfTurn
        halfTurn_halfTurn _ ((h3 ⟨key ?_ hv, key ?_ hv'⟩).trans (map_zero _).symm)
      · rintro _ ⟨s, rfl⟩
        exact ⟨σ s, (halfTurn_halfTurn _).symm⟩
      · rintro _ ⟨w, rfl⟩
        exact ⟨w, (halfTurn_halfTurn _).symm⟩
  card_ends c := by
    rw [← D.card_ends c]
    refine Nat.card_congr (Equiv.subtypeEquiv
      (Equiv.prodCongr (Equiv.refl _) (Function.Involutive.toPerm _ Bool.not_not)) fun x => ?_)
    show swapEnd _ = _ ↔ _
    rw [swapEnd_eq_inl]; rfl
  output c := ((D.output c).1, !(D.output c).2)
  target_output c := by
    show swapEnd (D.target ((D.output c).1, !!(D.output c).2)) = _
    rw [Bool.not_not, Prod.mk.eta, D.target_output]; rfl
  Loop := D.Loop
  loopBand l i := halfTurnBand (D.loopBand l i)
  loop_closes l := by
    obtain ⟨h1, h2⟩ := D.loop_closes l
    exact ⟨fun t => congrArg halfTurn (h1 t), h2.imp (fun h t => congrArg halfTurn (h t))
      (fun h t => congrArg halfTurn (h t))⟩
  loop_meets l i p l' i' q h := D.loop_meets l i p l' i' q (halfTurn_injective h)
  loop_mem l i p := halfTurn_mem_interior (D.loop_mem l i p)
  loop_disjoint l i p h := by
    refine D.loop_disjoint l i p ?_
    simp only [mem_union, mem_iUnion, mem_range] at h ⊢
    rcases h with ⟨e, q, hq⟩ | ⟨c, z, hz⟩
    · exact Or.inl ⟨e, (σ q.1, q.2), (halfTurn_injective hq).symm ▸ rfl⟩
    · exact Or.inr ⟨c, z, halfTurn_injective hz⟩
  vertical := by
    obtain ⟨ε, hε, htop, hbot, hpc, hlp⟩ := D.vertical
    refine ⟨ε, hε, fun e p h => ?_, fun e p h => ?_, fun c z => ?_, fun l i p => ?_⟩
    · change 1 - ε < 1 - ((D.band e).toFun (σ p.1, p.2)).2.2 at h
      obtain ⟨s, hs⟩ := hbot e (σ p.1, p.2) (by linarith)
      refine ⟨σ s, ?_⟩
      change halfTurn ((D.band e).toFun (σ (σ s), p.2)) =
        ((halfTurn ((D.band e).toFun (σ p.1, p.2))).1,
          (halfTurn ((D.band e).toFun (σ p.1, p.2))).2.1, 1)
      rw [symm_symm, hs]
      simp only [halfTurn, sub_zero]
    · change 1 - ((D.band e).toFun (σ p.1, p.2)).2.2 < ε at h
      obtain ⟨s, hs⟩ := htop e (σ p.1, p.2) (by linarith)
      refine ⟨σ s, ?_⟩
      change halfTurn ((D.band e).toFun (σ (σ s), p.2)) =
        ((halfTurn ((D.band e).toFun (σ p.1, p.2))).1,
          (halfTurn ((D.band e).toFun (σ p.1, p.2))).2.1, 0)
      rw [symm_symm, hs]
      simp only [halfTurn, sub_self]
    · have h := hpc c z
      change 1 - (D.piece c z).2.2 ∈ Icc ε (1 - ε)
      exact ⟨by linarith [h.2], by linarith [h.1]⟩
    · have h := hlp l i p
      change 1 - ((D.loopBand l i).toFun p).2.2 ∈ Icc ε (1 - ε)
      exact ⟨by linarith [h.2], by linarith [h.1]⟩

def throughBand (n k : ℕ) (hk : k < n) : EmbeddedBand 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) :=
  SmoothBandKit.ofPlaneMap (fun q => (throughX n k q.1 q.2, 1 / 2, 1 - q.1))
    (fun _ => (contDiff_throughPlane n k).contDiffAt) (throughPlane_fderiv_injective hk) (by
      rintro ⟨s, t⟩ ⟨s', t'⟩ h
      simp only [Function.comp_apply, SmoothBandKit.squareIncl, Prod.mk.injEq] at h
      have hs : (s : ℝ) = s' := by linarith [h.2.2]
      rw [← hs] at h
      have ht := (throughX_inj hk hk s.2 t.2 t'.2 h.1).2
      exact Prod.ext (Subtype.ext hs) (Subtype.ext ht))

def edgeBand (n : ℕ) : EmbeddedBand 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) :=
  SmoothBandKit.ofPlaneMap (fun q => (edgeX n q.1 q.2, edgeY (heightStep q.1) q.2, 1 - q.1 / 2))
    (contDiffAt_edgePlane n) (edgePlane_fderiv_injective n) (by
      rintro ⟨s, t⟩ ⟨s', t'⟩ h
      simp only [Function.comp_apply, SmoothBandKit.squareIncl, Prod.mk.injEq] at h
      have hs : (s : ℝ) = s' := by linarith [h.2.2]
      rw [← hs] at h
      have ht := edgeX_inj s.2 h.1
      exact Prod.ext (Subtype.ext hs) (Subtype.ext ht))

theorem throughBand_apply {n k : ℕ} (hk : k < n) (p : I × I) :
    (throughBand n k hk).toFun p = (throughX n k p.1 p.2, 1 / 2, 1 - (p.1 : ℝ)) := rfl

theorem edgeBand_apply (n : ℕ) (p : I × I) :
    (edgeBand n).toFun p = (edgeX n p.1 p.2, edgeY (heightStep p.1) p.2, 1 - (p.1 : ℝ) / 2) :=
  rfl

def leafTarget (x : List EndKind) :
    Option (Fin x.length) × Bool → Unit ⊕ (Fin (.edge :: x).length ⊕ Fin x.length)
  | (none, false) => .inr (.inl 0)
  | (none, true) => .inl ()
  | (some k, false) => .inr (.inl k.succ)
  | (some k, true) => .inr (.inr k)

def leafBand (x : List EndKind) : Option (Fin x.length) → EmbeddedBand 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)
  | none => edgeBand x.length
  | some k => throughBand x.length k k.2

private theorem leafBand_some_ne_disk {x : List EndKind} (k : Fin x.length) (p : I × I) (z : ℂ)
    (hz : 1 / 2 ≤ ‖z‖) : (leafBand x (some k)).toFun p ≠ leafDisk z := by
  intro h
  simp only [leafBand, throughBand_apply, leafDisk, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hs : (p.1 : ℝ) = 1 / 2 := by linarith
  have him : z.im = 0 := by linarith
  have hb := throughX_mem k.2 p.1.2 p.2.2
  rw [hs, heightStep_half] at hb
  rw [hs] at h1
  have hre : |z.re| < 5 / 16 := by
    rw [abs_lt] at hb ⊢; constructor <;> nlinarith [hb.1, hb.2]
  have hn := Complex.sq_norm z
  rw [Complex.normSq_apply, him] at hn
  nlinarith [abs_nonneg z.re, sq_abs z.re, norm_nonneg z]

theorem leafDisk_smooth :
    ContDiff ℝ ∞ leafDisk ∧ ∀ w, Function.Injective (fderiv ℝ leafDisk w) := by
  set L : ℂ →L[ℝ] ℝ × ℝ × ℝ :=
    ((2 / 5 : ℝ) • Complex.reCLM).prod (((1 / 5 : ℝ) • Complex.imCLM).prod 0)
  have he : leafDisk = fun w => ((1 / 2 : ℝ), (1 / 2 : ℝ), (1 / 2 : ℝ)) + L w := by
    funext w
    simp [leafDisk, L]
  refine ⟨by rw [he]; exact contDiff_const.add L.contDiff, fun w => ?_⟩
  rw [he, (L.hasFDerivAt.const_add _).fderiv]
  intro v v' h
  simp only [L, ContinuousLinearMap.prod_apply, FunLike.coe_smul, Pi.smul_apply,
    Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul, Prod.mk.injEq] at h
  exact Complex.ext (by linarith [h.1]) (by linarith [h.2.1])

def leafDiagram (x : List EndKind) : ClasperDiagram (.edge :: x) x where
  Constituent := Unit
  kind _ := .leaf
  Edge := Option (Fin x.length)
  sort e := e.elim .edge x.get
  target := leafTarget x
  piece _ := ⟨fun z => leafDisk z, by unfold leafDisk; fun_prop⟩
  piece_tame _ := ⟨⟨fun q => (1 / 2 + 2 / 5 * (q.1 : ℂ).re, 1 / 2 + 1 / 5 * (q.1 : ℂ).im,
      1 / 2 + ((q.2 : ℝ) - 1 / 2) / 100), by fun_prop⟩, by
    rintro ⟨z, v⟩ ⟨z', v'⟩ h
    simp only [ContinuousMap.coe_mk, Prod.mk.injEq] at h
    exact Prod.ext (Subtype.ext (Complex.ext (by linarith [h.1]) (by linarith [h.2.1])))
      (Subtype.ext (by linarith [h.2.2])), fun z => by
        simp only [ContinuousMap.coe_mk, leafDisk, sub_self, zero_div, add_zero]⟩
  piece_smooth _ := ⟨univ, isOpen_univ, subset_univ _, leafDisk,
    leafDisk_smooth.1.contDiffOn, fun z _ => leafDisk_smooth.2 z, fun _ => rfl⟩
  band := leafBand x
  piece_injective := by
    rintro ⟨⟨⟩, z⟩ ⟨⟨⟩, z'⟩ h
    simp only [ContinuousMap.coe_mk, leafDisk, Prod.mk.injEq] at h
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext
      (Complex.ext (by linarith [h.1]) (by linarith [h.2.1]))))
  band_injective := by
    rintro ⟨e, s, t⟩ ⟨e', s', t'⟩ h
    rcases e with _ | k <;> rcases e' with _ | k' <;>
      simp only [leafBand, edgeBand_apply, throughBand_apply,
        Prod.mk.injEq] at h
    · have hs : (s : ℝ) = s' := by linarith [h.2.2]
      rw [← hs] at h
      have ht := edgeX_inj s.2 h.1
      exact Prod.ext rfl (Prod.ext (Subtype.ext hs) (Subtype.ext ht))
    · have hr : heightStep s = 0 := by
        have : heightStep s * (1 / 5 * Real.sqrt (1 - (((t : ℝ) - 1 / 2) / 2) ^ 2)) = 0 := by
          unfold edgeY at h; linarith [h.2.1]
        exact (mul_eq_zero.1 this).resolve_right (by have := leafEnd_root_pos t.2; positivity)
      have hs4 : (s : ℝ) ≤ 1 / 4 := by
        have := Real.smoothTransition.zero_iff_nonpos.1 hr; linarith
      have hr' : heightStep s' = 0 := heightStep_of_le (by linarith [h.2.2])
      simp only [edgeX, throughX, hr, hr'] at h
      have hle : (1 / 4 + (t : ℝ) / 2) / ((x.length : ℝ) + 1) ≤ (3 / 4) / ((x.length : ℝ) + 1) :=
        div_le_div_of_nonneg_right (by linarith [t.2.2]) (by positivity)
      have hge : (5 / 4) / ((x.length : ℝ) + 1) ≤
          ((k' : ℝ) + 1 + (1 / 4 + t' / 2)) / ((x.length : ℝ) + 1) :=
        div_le_div_of_nonneg_right (by linarith [t'.2.1, (Nat.cast_nonneg k' : (0 : ℝ) ≤ k')])
          (by positivity)
      have hlt : (3 / 4) / ((x.length : ℝ) + 1) < (5 / 4) / ((x.length : ℝ) + 1) :=
        div_lt_div_of_pos_right (by norm_num) (by positivity)
      linarith [h.1]
    · have hs' : heightStep s' = 0 := by
        have : heightStep s' * (1 / 5 * Real.sqrt (1 - (((t' : ℝ) - 1 / 2) / 2) ^ 2)) = 0 := by
          unfold edgeY at h; linarith [h.2.1]
        exact (mul_eq_zero.1 this).resolve_right (by have := leafEnd_root_pos t'.2; positivity)
      have hs4 : (s' : ℝ) ≤ 1 / 4 := by
        have := Real.smoothTransition.zero_iff_nonpos.1 hs'; linarith
      have hr : heightStep s = 0 := heightStep_of_le (by linarith [h.2.2])
      simp only [edgeX, throughX, hr, hs'] at h
      have hle : (1 / 4 + (t' : ℝ) / 2) / ((x.length : ℝ) + 1) ≤ (3 / 4) / ((x.length : ℝ) + 1) :=
        div_le_div_of_nonneg_right (by linarith [t'.2.2]) (by positivity)
      have hge : (5 / 4) / ((x.length : ℝ) + 1) ≤
          ((k : ℝ) + 1 + (1 / 4 + t / 2)) / ((x.length : ℝ) + 1) :=
        div_le_div_of_nonneg_right (by linarith [t.2.1, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
          (by positivity)
      have hlt : (3 / 4) / ((x.length : ℝ) + 1) < (5 / 4) / ((x.length : ℝ) + 1) :=
        div_lt_div_of_pos_right (by norm_num) (by positivity)
      linarith [h.1]
    · have hs : (s : ℝ) = s' := by linarith [h.2.2]
      rw [← hs] at h
      obtain ⟨hk, ht⟩ := throughX_inj k.2 k'.2 s.2 t.2 t'.2 h.1
      obtain rfl : k = k' := Fin.ext hk
      exact Prod.ext rfl (Prod.ext (Subtype.ext hs) (Subtype.ext ht))
  piece_mem _ z := by
    have hz := z.2.2
    have a := abs_le.1 ((Complex.abs_re_le_norm (z : ℂ)).trans hz)
    have b := abs_le.1 ((Complex.abs_im_le_norm (z : ℂ)).trans hz)
    exact mem_interior_cube_of_mem_Ioo ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      ⟨by norm_num, by norm_num⟩
  band_mem e p := by
    obtain ⟨⟨s0, s1⟩, ⟨t0, t1⟩⟩ := (⟨p.1.2, p.2.2⟩ : (p.1 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ _)
    rcases e with _ | k
    · have hr := leafEnd_root_pos p.2.2
      have hr1 : Real.sqrt (1 - (((p.2 : ℝ) - 1 / 2) / 2) ^ 2) ≤ 1 :=
        Real.sqrt_le_one.2 (by nlinarith)
      have hA : 0 < (1 / 4 + (p.2 : ℝ) / 2) / ((x.length : ℝ) + 1) := by positivity
      have hA1 : (1 / 4 + (p.2 : ℝ) / 2) / ((x.length : ℝ) + 1) < 1 := by
        rw [div_lt_one (by positivity)]
        linarith [(Nat.cast_nonneg x.length : (0 : ℝ) ≤ x.length)]
      have hB : 0 < 1 / 2 + 2 / 5 * (((p.2 : ℝ) - 1 / 2) / 2) := by linarith
      have hB1 : 1 / 2 + 2 / 5 * (((p.2 : ℝ) - 1 / 2) / 2) < 1 := by linarith
      obtain ⟨r0, r1⟩ := heightStep_mem p.1
      have hx := convex_comb_pos hA hB ⟨r0, r1⟩
      have hx1 := convex_comb_pos (sub_pos.2 hA1) (sub_pos.2 hB1) ⟨r0, r1⟩
      simp only [leafBand, edgeBand_apply, edgeX, edgeY]
      have hy0 := mul_nonneg r0 hr.le
      have hy1 := mul_le_mul r1 hr1 hr.le zero_le_one
      refine ⟨mem_cube_of_mem_Icc ⟨hx.le, by linarith⟩ ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩, fun hp => mem_interior_cube_of_mem_Ioo ⟨hx, by linarith⟩
        ⟨by linarith, by linarith⟩ ⟨by linarith [hp.1], by linarith [hp.1]⟩⟩
    · have hx := throughX_mem_Ioo k.2 p.1.2 p.2.2
      simp only [leafBand, throughBand_apply]
      exact ⟨mem_cube_of_mem_Icc ⟨hx.1.le, hx.2.le⟩ ⟨by norm_num, by norm_num⟩
        ⟨by linarith, by linarith⟩,
        fun hp => mem_interior_cube_of_mem_Ioo hx ⟨by norm_num, by norm_num⟩
          ⟨by linarith [hp.2], by linarith [hp.1]⟩⟩
  end_mem e s t c h := by
    rcases e with _ | k <;> rcases s with _ | _ <;> simp only [List.length_cons, leafTarget,
      reduceCtorEq] at h
    refine ⟨⟨leafEnd t, ?_⟩, norm_leafEnd t.2, ?_⟩
    · show 1 / 2 ≤ _ ∧ _ ≤ 1
      rw [norm_leafEnd t.2]; norm_num
    · simp only [ContinuousMap.coe_mk, leafBand, edgeBand_apply, leafDisk,
        leafEnd_re, leafEnd_im, edgeX, edgeY, Prod.mk.injEq]
      norm_num [heightStep_one]
  free_end e s i h := by
    rcases e with _ | k <;> rcases s with _ | _ <;> simp only [leafTarget] at h
    · cases h
      refine ⟨rfl, false, by simp, fun t => Prod.ext ?_ (Prod.ext ?_ ?_)⟩ <;>
        simp only [leafBand, edgeBand_apply, edgeX, edgeY, endArc, one_div, ne_eq,
          OfNat.ofNat_ne_zero,
          not_false_eq_true, div_mul_div_cancel₀', Bool.false_eq_true, ↓reduceIte,
          heightStep_zero,
          Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero, zero_div,
          List.length_cons, Sum.elim_inl, Fin.coe_ofNat_eq_mod, Nat.zero_mod, CharP.cast_eq_zero,
          zero_add, Nat.cast_add, Nat.cast_one]
    · cases h
    · cases h
      refine ⟨rfl, false, by simp, fun t => Prod.ext ?_ (Prod.ext ?_ ?_)⟩ <;>
        simp only [leafBand, throughBand_apply, throughX, endArc, one_div, Bool.false_eq_true,
          ↓reduceIte,
          heightStep_zero,
          Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero, mul_zero,
          mul_one, add_sub_cancel, List.length_cons, Sum.elim_inl, Fin.val_succ, Nat.cast_add,
          Nat.cast_one]
      ring
    · cases h
      refine ⟨rfl, false, by simp, fun t => Prod.ext ?_ (Prod.ext ?_ ?_)⟩ <;>
        simp only [leafBand, throughBand_apply, throughX, endArc, one_div, ↓reduceIte,
          heightStep_one,
          Icc.coe_one, sub_self, zero_mul, one_mul, zero_add, mul_one,
          mul_zero, sub_zero, add_sub_cancel, List.length_cons, Sum.elim_inr, Bool.false_eq_true]
      ring
  ends_unique := by
    rintro (i | i)
    · refine Fin.cases ⟨(none, false), rfl, ?_⟩ (fun k => ⟨(some k, false), rfl, ?_⟩) i
      · rintro ⟨_ | k', _ | _⟩ h <;> simp only [List.length_cons, leafTarget,
          Sum.inr.injEq, Sum.inl.injEq, Fin.succ_ne_zero, reduceCtorEq] at h ⊢
      · rintro ⟨_ | k', _ | _⟩ h <;> simp only [List.length_cons, leafTarget,
          Sum.inr.injEq, Sum.inl.injEq, Fin.succ_inj, Prod.mk.injEq, Option.some.injEq, and_true,
          reduceCtorEq] at h ⊢
        · exact absurd h.symm (Fin.succ_ne_zero _)
        · exact h
    · refine ⟨(some i, true), rfl, ?_⟩
      rintro ⟨_ | k', _ | _⟩ h <;> simp only [List.length_cons, leafTarget,
        Sum.inr.injEq, Prod.mk.injEq, Option.some.injEq, and_true, reduceCtorEq] at h ⊢
      exact h
  strand_ends e h := by
    rcases e with _ | k
    · cases h
    · exact ⟨⟨k.succ, rfl⟩, k, rfl⟩
  band_meets e p c z h := by
    rcases e with _ | k
    · rw [show (none : Option (Fin x.length)).elim EndKind.edge x.get = .edge from rfl, if_pos rfl]
      simp only [leafBand, edgeBand_apply, ContinuousMap.coe_mk,
        leafDisk, Prod.mk.injEq] at h
      exact Or.inr ⟨Subtype.ext (show (p.1 : ℝ) = 1 by linarith [h.2.2]), rfl⟩
    · exact absurd h (leafBand_some_ne_disk k p z z.2.1)
  card_ends _ := by
    show _ = 1
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨?_⟩, ⟨⟨(none, true), rfl⟩⟩⟩
    rintro ⟨⟨_ | k, _ | _⟩, h⟩ ⟨⟨_ | k', _ | _⟩, h'⟩ <;>
      simp only [List.length_cons, leafTarget, reduceCtorEq] at h h' ⊢
  output c := absurd c.2 (by simp only [reduceCtorEq, not_false_eq_true])
  target_output c := absurd c.2 (by simp only [reduceCtorEq, not_false_eq_true])
  vertical := by
    refine ⟨1 / 8, by norm_num, fun e p h => ?_, fun e p h => ?_, fun _ z => ?_,
      fun l => by cases l⟩
    · rcases e with _ | k
      · simp only [leafBand, edgeBand_apply] at h ⊢
        have h0 : heightStep (p.1 : ℝ) = 0 := heightStep_of_le (by linarith)
        refine ⟨0, ?_⟩
        simp only [Icc.coe_zero, edgeX, h0, heightStep_zero, zero_div, sub_zero]
      · simp only [leafBand, throughBand_apply] at h ⊢
        have h0 : heightStep (p.1 : ℝ) = 0 := heightStep_of_le (by linarith)
        refine ⟨0, ?_⟩
        simp only [Icc.coe_zero, throughX, h0, heightStep_zero, sub_zero]
    · rcases e with _ | k
      · simp only [leafBand, edgeBand_apply] at h
        linarith [p.1.2.2]
      · simp only [leafBand, throughBand_apply] at h ⊢
        have h1 : heightStep (p.1 : ℝ) = 1 := heightStep_of_ge (by linarith)
        refine ⟨1, ?_⟩
        simp only [Icc.coe_one, throughX, h1, heightStep_one, sub_self]
    · show (1 / 2 : ℝ) ∈ Icc (1 / 8) (1 - 1 / 8)
      constructor <;> norm_num

def leafAction (x : List EndKind) : Class (.edge :: x) x := Quot.mk _ (leafDiagram x)

def leafCoaction (x : List EndKind) : Class x (.edge :: x) := Quot.mk _ (leafDiagram x).rotate

def IsEdgeWord (w : List EndKind) : Prop := ∀ k ∈ w, k = .edge

end ClasperDiagram

open ClasperDiagram

structure ClasperDiagramCategory where
  comp {a b c : List EndKind} : Class a b → Class b c → Class a c
  id (a : List EndKind) : Class a a
  id_comp {a b : List EndKind} (f : Class a b) : comp (id a) f = f
  comp_id {a b : List EndKind} (f : Class a b) : comp f (id b) = f
  assoc {a b c d : List EndKind} (f : Class a b) (g : Class b c) (h : Class c d) :
    comp (comp f g) h = comp f (comp g h)
  comp_mk {a b c : List EndKind} (D : ClasperDiagram a b) (D' : ClasperDiagram b c)
    (P : ClasperDiagram a c) : D.IsPasting D' P → comp (Quot.mk _ D) (Quot.mk _ D') = Quot.mk _ P
  id_mk {a : List EndKind} (D : ClasperDiagram a a) : D.IsVertical → id a = Quot.mk _ D

namespace ClasperDiagramCategory

variable (C : ClasperDiagramCategory)

structure Obj (C : ClasperDiagramCategory) where
  as : List EndKind

instance : Category C.Obj where
  Hom X Y := Class X.as Y.as
  id X := C.id X.as
  comp := C.comp
  id_comp := C.id_comp
  comp_id := C.comp_id
  assoc := C.assoc

class IsBraidedStrict [MonoidalCategory C.Obj] [BraidedCategory C.Obj] : Prop where
  tensorObj_eq (X Y : C.Obj) : X ⊗ Y = ⟨X.as ++ Y.as⟩
  tensorUnit_eq : 𝟙_ C.Obj = ⟨[]⟩
  associator_eq (X Y Z : C.Obj) :
    (α_ X Y Z).hom = eqToHom (by simp only [tensorObj_eq, List.append_assoc])
  leftUnitor_eq (X : C.Obj) :
    (λ_ X).hom = eqToHom (by simp only [tensorObj_eq, tensorUnit_eq, List.nil_append])
  rightUnitor_eq (X : C.Obj) :
    (ρ_ X).hom = eqToHom (by simp only [tensorObj_eq, tensorUnit_eq, List.append_nil])
  tensorHom_mk {a b a' b' : List EndKind} (D : ClasperDiagram a b) (D' : ClasperDiagram a' b')
    (P : ClasperDiagram (a ++ a') (b ++ b')) : D.IsJuxtaposition D' P →
      (Quot.mk _ D : (⟨a⟩ : C.Obj) ⟶ ⟨b⟩) ⊗ₘ (Quot.mk _ D' : (⟨a'⟩ : C.Obj) ⟶ ⟨b'⟩) =
        eqToHom (tensorObj_eq _ _) ≫ (Quot.mk _ P : (⟨a ++ a'⟩ : C.Obj) ⟶ ⟨b ++ b'⟩) ≫
          eqToHom (tensorObj_eq _ _).symm
  braiding_mk {a b : List EndKind} (D : ClasperDiagram (a ++ b) (b ++ a)) : D.IsCrossing →
    (β_ (⟨a⟩ : C.Obj) ⟨b⟩).hom = eqToHom (tensorObj_eq _ _) ≫
      (Quot.mk _ D : (⟨a ++ b⟩ : C.Obj) ⟶ ⟨b ++ a⟩) ≫ eqToHom (tensorObj_eq _ _).symm

def edgeWords : ObjectProperty C.Obj := fun X => IsEdgeWord X.as

instance [MonoidalCategory C.Obj] [BraidedCategory C.Obj] [C.IsBraidedStrict] :
    C.edgeWords.IsMonoidal where
  prop_unit := by rw [IsBraidedStrict.tensorUnit_eq]; intro k hk; simp only [List.not_mem_nil] at hk
  prop_tensor X Y hX hY := by
    rw [IsBraidedStrict.tensorObj_eq]
    intro k hk
    exact (List.mem_append.1 hk).elim (hX k) (hY k)

end ClasperDiagramCategory
