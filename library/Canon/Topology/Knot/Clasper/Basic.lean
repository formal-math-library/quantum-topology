import Canon.Skein.Link.Framed
import Canon.Topology.Knot.Clasper.Pattern

noncomputable section

open Set unitInterval
open scoped Manifold ContDiff

local notation "½" => (⟨1 / 2, by norm_num, by norm_num⟩ : I)

namespace FramedLink

variable {M : Type*} [TopologicalSpace M] (L : FramedLink M)

def tubeExterior : Set M :=
  (⋃ k, L.toFun k '' {x | (x.2.1 : ℝ) ∈ Ioo 0 1 ∧ (x.2.2 : ℝ) ∈ Ioo 0 1})ᶜ

def squareFrontier : Set (I × I) := {q | q.1 = 0 ∨ q.1 = 1 ∨ q.2 = 0 ∨ q.2 = 1}

def SurgeryGluing : L.tubeExterior ⊕ (Σ _ : L.ι, Metric.closedBall (0 : ℂ) 1 × squareFrontier) →
    L.tubeExterior ⊕ (Σ _ : L.ι, Metric.closedBall (0 : ℂ) 1 × squareFrontier) → Prop :=
  fun a b => ∃ (k : L.ι) (ζ : Circle) (q : squareFrontier) (h : _),
    a = .inl ⟨L.toFun k (ζ, q), h⟩ ∧
      b = .inr ⟨k, ⟨ζ, mem_closedBall_zero_iff.2 (Circle.norm_coe ζ).le⟩, q⟩

abbrev Surgered : Type _ := Quot L.SurgeryGluing

end FramedLink

namespace BasicClasper

/-- The centres `-2` and `2` of the two leaves in the model of a basic clasper. -/
def center (i : Fin 2) : ℂ := ![-2, 2] i

/-- The model of a regular neighbourhood of a basic clasper: a thickened disc with two holes,
which contains the two annuli `modelLeaf i` and the band `modelEdge` that joins them. -/
def model : Set (ℂ × ℝ) :=
  {p | ‖p.1‖ ≤ 5 ∧ 1 / 4 ≤ ‖p.1 - center 0‖ ∧ 1 / 4 ≤ ‖p.1 - center 1‖ ∧ |p.2| ≤ 1}

def modelLeaf (i : Fin 2) : Set (ℂ × ℝ) :=
  {p | 1 / 2 ≤ ‖p.1 - center i‖ ∧ ‖p.1 - center i‖ ≤ 1 ∧ p.2 = 0}

def modelEdge : Set (ℂ × ℝ) :=
  {p | |p.1.im| ≤ 1 / 4 ∧ |p.1.re| ≤ 3 / 2 ∧ 1 ≤ ‖p.1 - center 0‖ ∧ 1 ≤ ‖p.1 - center 1‖ ∧ p.2 = 0}

def modelChart : C(SkeinCube, model) :=
  ⟨fun p => ⟨(((4 + p.1.1 / 10 : ℝ) : ℂ) + ((p.1.2.1 / 10 : ℝ) : ℂ) * Complex.I, p.1.2.2 / 10), by
    obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := p.2
    simp only [Prod.fst_neg, Prod.snd_neg, Prod.fst_one, Prod.snd_one] at *
    have hx : |4 + p.1.1 / 10| ≤ 41 / 10 := abs_le.2 ⟨by linarith, by linarith⟩
    have hy : |p.1.2.1 / 10| ≤ 1 / 10 := abs_le.2 ⟨by linarith, by linarith⟩
    have a := Complex.norm_le_abs_re_add_abs_im
      (((4 + p.1.1 / 10 : ℝ) : ℂ) + ((p.1.2.1 / 10 : ℝ) : ℂ) * Complex.I)
    have b := Complex.abs_re_le_norm
      (((4 + p.1.1 / 10 : ℝ) : ℂ) + ((p.1.2.1 / 10 : ℝ) : ℂ) * Complex.I - center 0)
    have c := Complex.abs_re_le_norm
      (((4 + p.1.1 / 10 : ℝ) : ℂ) + ((p.1.2.1 / 10 : ℝ) : ℂ) * Complex.I - center 1)
    simp only [center, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.sub_re,
      Complex.neg_re, Complex.re_ofNat, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofReal_mul,
      Complex.im_ofReal_mul, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero,
      zero_add] at a b c
    simp only [model, mem_ofPred_eq]
    refine ⟨by linarith, le_trans ?_ b, le_trans ?_ c, abs_le.2 ⟨by linarith, by linarith⟩⟩ <;>
      exact le_trans (by linarith) (le_abs_self _)⟩, by fun_prop⟩

/-- The two clasped tubes in the model.  Their cores are circles of radius `5 / 2` about the two
centres; over the upper crossing point the first passes below the second and over the lower one
above it, so that, both running anticlockwise seen from above, they have linking number `-1`. -/
def claspFun (i : Fin 2) (x : Circle × I × I) : ℂ × ℝ :=
  (center i + ((5 / 2 + ((x.2.2 : ℝ) - 1 / 2) / 5 : ℝ) : ℂ) * x.1,
    ![-3 / 4, 0] i * (x.1 : ℂ).im + ((x.2.1 : ℝ) - 1 / 2) / 5)

def claspMap (i : Fin 2) : C(Circle × I × I, model) :=
  ⟨fun x => ⟨claspFun i x, by
    obtain ⟨ζ, s, u⟩ := x
    have hu1 := u.2.1; have hu2 := u.2.2; have hs1 := s.2.1; have hs2 := s.2.2
    obtain ⟨him1, him2⟩ :=
      abs_le.1 ((Complex.abs_im_le_norm (ζ : ℂ)).trans (Circle.norm_coe ζ).le)
    simp only [model, mem_ofPred_eq, claspFun, add_sub_right_comm (center i)]
    generalize hr : (5 / 2 + ((u : ℝ) - 1 / 2) / 5 : ℝ) = r
    have hn : ‖(r : ℂ) * ζ‖ = r := by
      rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
        Real.norm_of_nonneg (by linarith)]
    have key : ∀ a : ℂ, ‖a‖ - r ≤ ‖a + r * ζ‖ ∧ r - ‖a‖ ≤ ‖a + r * ζ‖ ∧
        ‖a + r * ζ‖ ≤ ‖a‖ + r := fun a => by
      have h1 := abs_le.1 (abs_norm_sub_norm_le a (-(r * ζ)))
      have h2 := norm_add_le a (r * ζ)
      rw [norm_neg, hn, sub_neg_eq_add] at h1
      rw [hn] at h2
      exact ⟨by linarith, by linarith, h2⟩
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, center, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    · refine ⟨le_trans (key _).2.2 ?_, le_trans ?_ (key _).2.1, le_trans ?_ (key _).1,
        abs_le.2 ⟨?_, ?_⟩⟩ <;> norm_num <;> linarith
    · refine ⟨le_trans (key _).2.2 ?_, le_trans ?_ (key _).1, le_trans ?_ (key _).2.1,
        abs_le.2 ⟨?_, ?_⟩⟩ <;> norm_num <;> linarith⟩,
  Continuous.subtype_mk (by unfold claspFun; fun_prop) _⟩

def modelClasp : FramedLink model where
  ι := Fin 2
  toFun := claspMap
  injective := by
    have hn : ∀ z : Circle, (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := fun z => by
      have := Complex.sq_norm (z : ℂ)
      rw [Circle.norm_coe, Complex.normSq_apply] at this
      linarith
    have same : ∀ i (ζ ζ' : Circle) (s s' u u' : I),
        claspFun i (ζ, s, u) = claspFun i (ζ', s', u') → ζ = ζ' ∧ s = s' ∧ u = u' := by
      intro i ζ ζ' s s' u u' h
      simp only [claspFun, Prod.mk.injEq, add_right_inj] at h
      obtain ⟨hw, hz⟩ := h
      have hre := congrArg Complex.re hw
      have him := congrArg Complex.im hw
      simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul] at hre him
      have hu1 := u.2.1; have hu2 := u.2.2; have hu1' := u'.2.1; have hu2' := u'.2.2
      set r : ℝ := 5 / 2 + ((u : ℝ) - 1 / 2) / 5 with hrd
      set r' : ℝ := 5 / 2 + ((u' : ℝ) - 1 / 2) / 5 with hrd'
      have e : (r - r') * (r + r') = 0 := by
        linear_combination (r * (ζ : ℂ).re + r' * (ζ' : ℂ).re) * hre +
          (r * (ζ : ℂ).im + r' * (ζ' : ℂ).im) * him - r ^ 2 * hn ζ + r' ^ 2 * hn ζ'
      have hrr : r = r' := by
        rcases mul_eq_zero.1 e with h | h
        · linarith
        · linarith
      have hr0 : r ≠ 0 := by linarith
      rw [← hrr] at hre him
      have ha := mul_left_cancel₀ hr0 hre
      have hb := mul_left_cancel₀ hr0 him
      rw [hb] at hz
      exact ⟨Circle.coe_inj.1 (Complex.ext ha hb), Subtype.ext (by linarith),
        Subtype.ext (by linarith)⟩
    have cross : ∀ (ζ ζ' : Circle) (s s' u u' : I),
        claspFun 0 (ζ, s, u) ≠ claspFun 1 (ζ', s', u') := by
      intro ζ ζ' s s' u u' h
      simp only [claspFun, Prod.mk.injEq, center] at h
      obtain ⟨hw, hz⟩ := h
      have hre := congrArg Complex.re hw
      have him := congrArg Complex.im hw
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.add_re,
        Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.neg_re,
        Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, neg_zero, zero_add, zero_mul]
        at hre him hz
      have hu1 := u.2.1; have hu2 := u.2.2; have hu1' := u'.2.1; have hu2' := u'.2.2
      have hs1 := s.2.1; have hs2 := s.2.2; have hs1' := s'.2.1; have hs2' := s'.2.2
      set r : ℝ := 5 / 2 + ((u : ℝ) - 1 / 2) / 5 with hrd
      set r' : ℝ := 5 / 2 + ((u' : ℝ) - 1 / 2) / 5 with hrd'
      have e1 : (r * (ζ : ℂ).re) ^ 2 + (r * (ζ : ℂ).im) ^ 2 = r ^ 2 := by
        linear_combination r ^ 2 * hn ζ
      have e2 : (r * (ζ : ℂ).re - 4) ^ 2 + (r * (ζ : ℂ).im) ^ 2 = r' ^ 2 := by
        rw [show r * (ζ : ℂ).re - 4 = r' * (ζ' : ℂ).re by linarith, him]
        linear_combination r' ^ 2 * hn ζ'
      have hX : 8 * (r * (ζ : ℂ).re) = r ^ 2 - r' ^ 2 + 16 := by linear_combination e1 - e2
      have hr2 : r ^ 2 ≤ (13 / 5) ^ 2 := sq_le_sq' (by linarith) (by linarith)
      have hr2' : (12 / 5) ^ 2 ≤ r' ^ 2 := sq_le_sq' (by linarith) (by linarith)
      have hr3 : (12 / 5) ^ 2 ≤ r ^ 2 := sq_le_sq' (by linarith) (by linarith)
      have hr3' : r' ^ 2 ≤ (13 / 5) ^ 2 := sq_le_sq' (by linarith) (by linarith)
      have hb : ((ζ : ℂ).im) ^ 2 ≤ (4 / 15) ^ 2 := sq_le_sq' (by linarith) (by linarith)
      have h1 : (r * (ζ : ℂ).re) ^ 2 ≤ (17 / 8) ^ 2 := sq_le_sq' (by linarith) (by linarith)
      have h2 : (r * (ζ : ℂ).im) ^ 2 ≤ (13 / 5) ^ 2 * (4 / 15) ^ 2 := by
        rw [mul_pow]
        exact mul_le_mul hr2 hb (sq_nonneg _) (by positivity)
      linarith
    rintro ⟨i, ζ, s, u⟩ ⟨j, ζ', s', u'⟩ h
    simp only [claspMap, ContinuousMap.coe_mk, Subtype.mk.injEq] at h
    have h' : claspFun i (ζ, s, u) = claspFun j (ζ', s', u') := h
    fin_cases i <;> fin_cases j
    · obtain ⟨rfl, rfl, rfl⟩ := same 0 ζ ζ' s s' u u' h'; rfl
    · exact (cross ζ ζ' s s' u u' h').elim
    · exact (cross ζ' ζ s' s u' u h'.symm).elim
    · obtain ⟨rfl, rfl, rfl⟩ := same 1 ζ ζ' s s' u u' h'; rfl

end BasicClasper

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (𝓜 : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A basic clasper in the oriented 3-manifold `(M, o)`: an embedding in the interior of `M` of
the model thickening of two annuli joined by a band.  The clasper itself is the image of the two
annuli and of the band, `leaf` and `edge`.

See more: standard textbooks
Convention: the surface comes with a parametrised thickening, its regular neighbourhood, that preserves orientation; the surface itself is not oriented. -/
structure BasicClasper [FiniteDimensional ℝ E] [IsManifold 𝓜 ∞ M]
    [SecondCountableTopology M] [Fact (Module.finrank ℝ E = 3)] (o : ManifoldOrientation 𝓜 M) where
  toFun : C(BasicClasper.model, M)
  injective : Function.Injective toFun
  mem_interior : ∀ x, toFun x ∈ 𝓜.interior M
  chart_mem : ∃ β ∈ SkeinCube.orientedCharts o,
    toFun.comp BasicClasper.modelChart ∈ isotopicBalls M β

namespace BasicClasper

variable {𝓜} [FiniteDimensional ℝ E] [IsManifold 𝓜 ∞ M]
  [SecondCountableTopology M] [Fact (Module.finrank ℝ E = 3)] {o : ManifoldOrientation 𝓜 M}
  (C : BasicClasper 𝓜 o)

def nbhd : Set M := range C.toFun

def leaf (i : Fin 2) : Set M := C.toFun '' ((↑) ⁻¹' modelLeaf i)

def edge : Set M := C.toFun '' ((↑) ⁻¹' modelEdge)

/-- The framed link of a basic clasper: the two clasped circles of the model, carried into `M`,
each framed by a parallel in its flat annulus. -/
def associatedLink : FramedLink M where
  ι := Fin 2
  toFun i := C.toFun.comp (modelClasp.toFun i)
  injective _ _ h := modelClasp.injective (C.injective h)

/-- Surgery on a basic clasper: surgery on `M` along its associated framed link.

See more: standard textbooks
Convention: the crossing change, given by a figure in the source, has the sense of `Clasper.GraphClasper.IsSurgeryTube`: both cores running anticlockwise seen from the same side, the linking number is −1; as a topological space, the gluing of two new solid tori to the exterior of the link. -/
abbrev Surgery : Type _ := C.associatedLink.Surgered

end BasicClasper

namespace Clasper

inductive ConstituentKind
  | leaf | diskLeaf | node | box
  deriving DecidableEq

def ConstituentKind.model : ConstituentKind → Set ℂ
  | .leaf => {z | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1}
  | _ => Metric.closedBall 0 1

def ConstituentKind.ends : ConstituentKind → ℕ
  | .leaf | .diskLeaf => 1
  | .node | .box => 3

end Clasper

variable {𝓜} in
structure Clasper [IsManifold 𝓜 ∞ M] {P : LinkPattern 𝓜 M} (γ : P.Link) where
  Constituent : Type
  [fintypeConstituent : Fintype Constituent]
  kind : Constituent → Clasper.ConstituentKind
  Edge : Type
  [fintypeEdge : Fintype Edge]
  target : Edge × Bool → Constituent
  piece : ∀ c, C((kind c).model, M)
  piece_tame : ∀ c, ∃ T : C((kind c).model × I, M), Function.Injective T ∧
    ∀ z, T (z, ½) = piece c z
  band : Edge → EmbeddedBand 𝓜 M
  piece_injective : Function.Injective fun x : Σ c, (kind c).model => piece x.1 x.2
  band_injective : Function.Injective fun x : Edge × I × I => (band x.1).toFun x.2
  end_mem : ∀ e b t, ∃ z : (kind (target (e, b))).model, ‖(z : ℂ)‖ = 1 ∧
    piece (target (e, b)) z = (band e).toFun (if b then 1 else 0, t)
  band_meets : ∀ e p c z, (band e).toFun p = piece c z →
    p.1 = 0 ∧ target (e, false) = c ∨ p.1 = 1 ∧ target (e, true) = c
  mem_interior : (∀ c z, piece c z ∈ 𝓜.interior M) ∧ ∀ e p, (band e).toFun p ∈ 𝓜.interior M
  disjoint_link : (∀ c z x, kind c ≠ .diskLeaf → piece c z ≠ γ.toFun x) ∧
    ∀ e p x, (band e).toFun p ≠ γ.toFun x
  diskLeaf_meets : ∀ c, kind c = .diskLeaf → {z | ∃ x, piece c z = γ.toFun x}.Finite ∧
    ∀ z x, piece c z = γ.toFun x → ‖(z : ℂ)‖ < 1 ∧
      ∃ T : C((kind c).model × I, M), Function.Injective T ∧ (∀ w, T (w, ½) = piece c w) ∧
        ∀ s, T (z, s) ∈ range γ.toFun
  card_ends : ∀ c, Nat.card {x // target x = c} = (kind c).ends
  output : {c // kind c = .box} → Edge × Bool
  target_output : ∀ c, target (output c) = c

attribute [instance] Clasper.fintypeConstituent Clasper.fintypeEdge

namespace Clasper

variable {𝓜} [IsManifold 𝓜 ∞ M] {P : LinkPattern 𝓜 M} {γ : P.Link} (G : Clasper γ)

def surface : Set M := (⋃ c, range (G.piece c)) ∪ ⋃ e, range (G.band e).toFun

structure Component where
  carrier : Set M
  exists_eq : ∃ x ∈ G.surface, carrier = connectedComponentIn G.surface x

def Component.constituents {G : Clasper γ} (K : G.Component) : Set G.Constituent :=
  {c | range (G.piece c) ⊆ K.carrier}

def Component.edges {G : Clasper γ} (K : G.Component) : Set G.Edge :=
  {e | range (G.band e).toFun ⊆ K.carrier}

def ConnectedBy (e : G.Edge) (P Q : G.Constituent) : Prop :=
  G.target (e, false) = P ∧ G.target (e, true) = Q ∨
    G.target (e, false) = Q ∧ G.target (e, true) = P

def Adjacent (P Q : G.Constituent) : Prop := ∃ e, G.ConnectedBy e P Q

/-- The cylinder about the disc of a node or a box. -/
def nodeModel : Set (ℂ × ℝ) := {p | ‖p.1‖ ≤ 3 ∧ |p.2| ≤ 3}

/-- The three leaves that replace a node, in the cylinder `nodeModel` about its disc: Borromean
rings in the three coordinate planes. -/
def borromeanLeaf : Fin 3 → Set (ℂ × ℝ) :=
  ![{p | p.2 = 0 ∧ 81 / 100 ≤ p.1.re ^ 2 / 4 + p.1.im ^ 2 ∧ p.1.re ^ 2 / 4 + p.1.im ^ 2 ≤ 1},
    {p | p.1.re = 0 ∧ 81 / 100 ≤ p.1.im ^ 2 / 4 + p.2 ^ 2 ∧ p.1.im ^ 2 / 4 + p.2 ^ 2 ≤ 1},
    {p | p.1.im = 0 ∧ 81 / 100 ≤ p.2 ^ 2 / 4 + p.1.re ^ 2 ∧ p.2 ^ 2 / 4 + p.1.re ^ 2 ≤ 1}]

/-- The parts, in the cylinder `nodeModel`, of the three edges that end in the leaves
`borromeanLeaf` of a node.  Each runs from its leaf to the side of the cylinder, where it is
flat. -/
def borromeanEdge : Fin 3 → Set (ℂ × ℝ) :=
  ![{p | p.2 = 0 ∧ |p.1.im| ≤ 1 / 4 ∧ 0 ≤ p.1.re ∧ 1 ≤ p.1.re ^ 2 / 4 + p.1.im ^ 2 ∧ ‖p.1‖ ≤ 3},
    {p | (p.1.re = 0 ∧ |p.2| ≤ 1 / 4 ∧ 0 ≤ p.1.im ∧ p.1.im ≤ 2 ∧ 1 ≤ p.1.im ^ 2 / 4 + p.2 ^ 2) ∨
      (2 ≤ p.1.im ∧ p.1.im ≤ 5 / 2 ∧ ∃ t : ℝ, |t| ≤ 1 / 4 ∧
        p.1.re = -(2 * (p.1.im - 2) * t) ∧ p.2 = (1 - 2 * (p.1.im - 2)) * t) ∨
      (p.2 = 0 ∧ |p.1.re| ≤ 1 / 4 ∧ 5 / 2 ≤ p.1.im ∧ ‖p.1‖ ≤ 3)},
    {p | |p.1.re| ≤ 1 / 4 ∧
      ((p.1.im = 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ 5 / 2 ∧ 1 ≤ p.1.re ^ 2 + p.2 ^ 2 / 4) ∨
        (p.2 = 5 / 2 ∧ -5 / 2 ≤ p.1.im ∧ p.1.im ≤ 0) ∨
        (p.1.im = -5 / 2 ∧ 0 ≤ p.2 ∧ p.2 ≤ 5 / 2) ∨
        (p.2 = 0 ∧ p.1.im ≤ -5 / 2 ∧ ‖p.1‖ ≤ 3))}]

/-- The three leaves that replace a box, in the cylinder `nodeModel` about its disc: `0` and `1` at
the two input ends, `2` at the output end.  The output leaf is an elliptic ring in the plane of the
disc.  Each input leaf is a smaller ring, tilted about its edge, and is linked once with the output
leaf.

The sense in which they are linked makes a box one of whose inputs is trivial act like a plain
edge without half twists: if all the leaves run anticlockwise seen from above, an input leaf and
the output leaf have linking number `1`, while the two leaves of a basic clasper are clasped with
linking number `-1`.  The mirror images of the input leaves would give an edge with a half
twist. -/
def boxLeaf : Fin 3 → Set (ℂ × ℝ) :=
  ![{p | p.2 = p.1.re + 1 ∧ 81 / 400 ≤ (p.1.re + 1) ^ 2 + (p.1.im - 1) ^ 2 ∧
      (p.1.re + 1) ^ 2 + (p.1.im - 1) ^ 2 ≤ 1 / 4},
    {p | p.2 = p.1.re - 1 ∧ 81 / 400 ≤ (p.1.re - 1) ^ 2 + (p.1.im - 1) ^ 2 ∧
      (p.1.re - 1) ^ 2 + (p.1.im - 1) ^ 2 ≤ 1 / 4},
    {p | p.2 = 0 ∧ 81 / 100 ≤ p.1.re ^ 2 / 4 + p.1.im ^ 2 ∧ p.1.re ^ 2 / 4 + p.1.im ^ 2 ≤ 1}]

/-- The parts, in the cylinder `nodeModel`, of the three edges that end in the leaves `boxLeaf`
of a box.  Each runs from its leaf to the side of the cylinder, where it is flat; the edges of the
two input leaves turn from the plane of the leaf to the plane of the disc by an eighth of a full
turn. -/
def boxEdge : Fin 3 → Set (ℂ × ℝ) :=
  ![{p | |p.1.re + 1| ≤ 1 / 8 ∧
      ((p.2 = p.1.re + 1 ∧ 1 ≤ p.1.im ∧ p.1.im ≤ 2 ∧
          1 / 4 ≤ (p.1.re + 1) ^ 2 + (p.1.im - 1) ^ 2) ∨
        (2 ≤ p.1.im ∧ p.1.im ≤ 5 / 2 ∧ p.2 = (5 - 2 * p.1.im) * (p.1.re + 1)) ∨
        (p.2 = 0 ∧ 5 / 2 ≤ p.1.im ∧ ‖p.1‖ ≤ 3))},
    {p | |p.1.re - 1| ≤ 1 / 8 ∧
      ((p.2 = p.1.re - 1 ∧ 1 ≤ p.1.im ∧ p.1.im ≤ 2 ∧
          1 / 4 ≤ (p.1.re - 1) ^ 2 + (p.1.im - 1) ^ 2) ∨
        (2 ≤ p.1.im ∧ p.1.im ≤ 5 / 2 ∧ p.2 = (5 - 2 * p.1.im) * (p.1.re - 1)) ∨
        (p.2 = 0 ∧ 5 / 2 ≤ p.1.im ∧ ‖p.1‖ ≤ 3))},
    {p | p.2 = 0 ∧ |p.1.re| ≤ 1 / 2 ∧ p.1.im ≤ 0 ∧ 1 ≤ p.1.re ^ 2 / 4 + p.1.im ^ 2 ∧ ‖p.1‖ ≤ 3}]

/-- Basic claspers that replace the clasper `G`, one for each of its edges, in a neighbourhood
`nbhd` of its surface.  A leaf stays where it is, and a disk-leaf loses an inner disc that contains
its common points with the link.  About each node and each box a cylinder is parametrised; in it a
node gives way to the three Borromean rings `borromeanLeaf` and a box to the three rings `boxLeaf`,
one at each of its ends.

See more: standard textbooks
Convention: the source draws the leaves of a box in a figure; here they are linked in the sense for which a box with a trivial disk-leaf at one input may be replaced by an edge without twists, as in move 3 of Habiro's Proposition 2.7. -/
structure BasicReplacement [FiniteDimensional ℝ E] [IsManifold 𝓜 ∞ M]
    [SecondCountableTopology M] [Fact (Module.finrank ℝ E = 3)] (o : ManifoldOrientation 𝓜 M) where
  nbhd : Set M
  surface_subset : G.surface ⊆ interior nbhd
  basic : G.Edge → BasicClasper 𝓜 o
  nbhd_subset : ∀ e, (basic e).nbhd ⊆ nbhd
  disjoint : Pairwise fun e e' => Disjoint (basic e).nbhd (basic e').nbhd
  basic_ne_link : ∀ e p x, (basic e).toFun p ≠ γ.toFun x
  nodeChart : ∀ c, G.kind c = .node ∨ G.kind c = .box → C(nodeModel, M)
  nodeChart_injective : ∀ c h, Function.Injective (nodeChart c h)
  nodeChart_mem : ∀ c h (f : C(SkeinCube, nodeModel)),
    (∀ p, (f p : ℂ × ℝ) = ((p.1.1 : ℂ) + (p.1.2.1 : ℂ) * Complex.I, p.1.2.2)) →
      ∃ β ∈ SkeinCube.orientedCharts o, (nodeChart c h).comp f ∈ isotopicBalls M β
  nodeChart_piece : ∀ c h,
    nodeChart c h '' {p | (p : ℂ × ℝ).2 = 0} = range (G.piece c)
  range_nodeChart_subset : ∀ c h, range (nodeChart c h) ⊆ nbhd
  nodeChart_ne_link : ∀ c h p x, nodeChart c h p ≠ γ.toFun x
  nodeChart_disjoint : ∀ c h c' h', c ≠ c' →
    Disjoint (range (nodeChart c h)) (range (nodeChart c' h'))
  nodeChart_inter_surface : ∀ c h, range (nodeChart c h) ∩ G.surface ⊆
    range (G.piece c) ∪ ⋃ x : {x // G.target x = c}, range (G.band x.1.1).toFun
  edge_mem : ∀ e (s t : I), (s : ℝ) ∈ Icc (1 / 3 : ℝ) (2 / 3) →
    (G.band e).toFun (s, t) ∈ (basic e).edge
  edge_subset : ∀ e, (basic e).edge ⊆ range (G.band e).toFun ∪
    ⋃ b, (range (G.piece (G.target (e, b))) ∪ ⋃ h, range (nodeChart (G.target (e, b)) h))
  leaf_eq : ∀ e b, G.kind (G.target (e, b)) = .leaf →
    (basic e).leaf (if b then 1 else 0) = range (G.piece (G.target (e, b)))
  diskLeaf_eq : ∀ e b, G.kind (G.target (e, b)) = .diskLeaf → ∃ r : ℝ, 0 < r ∧ r < 1 ∧
    (∀ z x, G.piece (G.target (e, b)) z = γ.toFun x → ‖(z : ℂ)‖ < r) ∧
    (basic e).leaf (if b then 1 else 0) = G.piece (G.target (e, b)) '' {z | r ≤ ‖(z : ℂ)‖}
  node_eq : ∀ c (h : G.kind c = .node), ∃ n : {x // G.target x = c} ≃ Fin 3,
    ∀ x : {x // G.target x = c},
    (∀ t, (G.band x.1.1).toFun (if x.1.2 then 1 else 0, t) ∈
      nodeChart c (.inl h) '' ((↑) ⁻¹' (borromeanEdge (n x) ∩ {p | ‖p.1‖ = 3}))) ∧
    (basic x.1.1).leaf (if x.1.2 then 1 else 0) =
      nodeChart c (.inl h) '' ((↑) ⁻¹' borromeanLeaf (n x)) ∧
    (basic x.1.1).edge ∩ range (nodeChart c (.inl h)) = ⋃ (y : {x // G.target x = c})
      (_ : y.1.1 = x.1.1), nodeChart c (.inl h) '' ((↑) ⁻¹' borromeanEdge (n y))
  box_eq : ∀ c (h : G.kind c = .box), ∃ n : {x // G.target x = c} ≃ Fin 3,
    n ⟨G.output ⟨c, h⟩, G.target_output ⟨c, h⟩⟩ = 2 ∧ ∀ x : {x // G.target x = c},
    (∀ t, (G.band x.1.1).toFun (if x.1.2 then 1 else 0, t) ∈
      nodeChart c (.inr h) '' ((↑) ⁻¹' (boxEdge (n x) ∩ {p | ‖p.1‖ = 3}))) ∧
    (basic x.1.1).leaf (if x.1.2 then 1 else 0) =
      nodeChart c (.inr h) '' ((↑) ⁻¹' boxLeaf (n x)) ∧
    (basic x.1.1).edge ∩ range (nodeChart c (.inr h)) = ⋃ (y : {x // G.target x = c})
      (_ : y.1.1 = x.1.1), nodeChart c (.inr h) '' ((↑) ⁻¹' boxEdge (n y))

variable {G} [FiniteDimensional ℝ E] [IsManifold 𝓜 ∞ M]
  [SecondCountableTopology M] [Fact (Module.finrank ℝ E = 3)] {o : ManifoldOrientation 𝓜 M}

def BasicReplacement.link (R : G.BasicReplacement o) : FramedLink M where
  ι := G.Edge × Fin 2
  toFun x := (R.basic x.1).associatedLink.toFun x.2
  injective := by
    rintro ⟨⟨e, i⟩, x⟩ ⟨⟨e', i'⟩, x'⟩ h
    have h' : (R.basic e).associatedLink.toFun i x = (R.basic e').associatedLink.toFun i' x' := h
    by_cases he : e = e'
    · subst he
      have := (R.basic e).associatedLink.injective (a₁ := (i, x)) (a₂ := (i', x')) h'
      cases this
      rfl
    · have h1 : (R.basic e).associatedLink.toFun i x ∈ (R.basic e).nbhd :=
        ⟨BasicClasper.modelClasp.toFun i x, rfl⟩
      have h2 : (R.basic e').associatedLink.toFun i' x' ∈ (R.basic e').nbhd :=
        ⟨BasicClasper.modelClasp.toFun i' x', rfl⟩
      rw [← h'] at h2
      exact (Set.disjoint_left.1 (R.disjoint he) h1 h2).elim

abbrev BasicReplacement.Surgery (R : G.BasicReplacement o) : Type _ := R.link.Surgered

end Clasper
