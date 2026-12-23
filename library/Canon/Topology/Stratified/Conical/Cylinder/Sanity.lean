/-
Tests for open embeddings of cylinders of singular manifolds and collar-gluings.
-/
import Canon.Topology.Stratified.Conical.Cylinder
import Canon.Lemmas.FurtherTheory.ConicalFamilies.LineProduct
import Canon.Lemmas.Topology.Conical.Composition
import Canon.Lemmas.Topology.Conical.CylinderReparam
import Canon.Lemmas.Topology.Conical.Generation.Slice
import Canon.Lemmas.Topology.Conical.MetStrata
import Canon.Lemmas.Topology.Conical.OpenSubspace
import Canon.Lemmas.Topology.Conical.DisjointUnion
import Canon.Lemmas.Topology.Conical.IdentityChart
import Canon.Lemmas.Topology.Conical.Euclidean
import Canon.Lemmas.Topology.Conical.OrderedLines
import Canon.Lemmas.Topology.Conical.TwoPoints
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Tests for open embeddings of cylinders

* Examples: the cylinder on two ordered points is two lines ordered alike, and not inversely;
  the cylinder on the point is the line, and so is its translate; the cylinder on `ℝᵐ` is
  `ℝᵐ⁺¹` by every linear isomorphism, so the cylinder on the line is the plane with either order
  of coordinates; the cylinder on the empty space embeds in every space, by the empty map.
* Non-examples: the cubed coordinate, an open embedding of spaces which is not an isomorphism of
  singular manifolds; the two copies of the line laid on one line, which meet every condition on
  the charts but are no embedding.
  And the two copies of the line in the sum of two lines, which meet every condition on spaces and
  charts but take the one stratum of two points to two incomparable strata.
* Properties: the image is open and is covered by the products of the charts; the place of the
  coordinate of the line among the coordinates of a chart does not matter.
* The notion of an isomorphism onto the image: a cylinder embedding is one; over a finite poset
  with every value taken it is nothing else; in general every isomorphism is a cylinder embedding
  of a singular manifold on the same points, and a point with a further, empty stratum shows that
  the structure on it may have to change for that.
* Collar-gluings: a continuous function with values in `[-1, 1]` is one exactly when the part of the
  manifold over the open interval is isomorphic to a product with the line, over one fixed coordinate;
  that part is the product of the interval with the level set at zero, the orientation does not matter,
  and a collar-gluing with a value in the open interval has all of them.  The coordinate of the line cut
  off at `-1` and `1` glues the product of any singular manifold with the line from the products with
  two half-lines.  A function of the line with values in the open interval is one exactly when it is a
  diffeomorphism, so neither the cubed coordinate nor `t + t |t|` gives one; the constant zero is one on
  the empty manifold only, and the constant two on no other manifold.
-/

noncomputable section

namespace CylinderSanity

open Topology Topology.ConicalLevel Set Filter
open FurtherTheory (lineProduct mem_charts_lineProduct)

/-- The vector of the line with coordinate `t`. -/
def vec (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ => t

theorem vec_apply (v : EuclideanSpace ℝ (Fin 1)) : vec (v 0) = v := by
  refine PiLp.ext fun i => ?_
  rw [Subsingleton.elim i 0]
  rfl

/-- The chart of the line that adds `a` to the coordinate. -/
theorem translate_mem_charts (a : ℝ) {d : ℕ} (hd : d = 0) {L : StratifiedSpace.{0}}
    (b : ConicallySmoothStructure L) (hL : IsEmpty L.carrier) (hb : b.1 < 1) :
    (⟨d + 1, L, b, fun z => vec (z.1 0 + a)⟩ :
      BasicChart ConicallySmoothStructure (Conical.euclidean 1).toStratifiedSpace) ∈
        (Conical.euclidean 1).charts := by
  subst hd
  let τ : BasicChart ConicallySmoothStructure (Conical.euclidean 1).toStratifiedSpace :=
    ⟨1, L, b, fun z => vec (z.1 0 + a)⟩
  have : IsEmpty τ.link.carrier := hL
  have hv : (fun z : EuclideanSpace ℝ (Fin 1) × OpenCone L.carrier => vec (z.1 0 + a)) =
      fun z => z.1 + vec a := funext fun z => PiLp.ext fun i => by
    rw [Subsingleton.elim i 0]
    rfl
  have hemb : IsOpenEmbedding τ.map := by
    show IsOpenEmbedding fun z : EuclideanSpace ℝ (Fin 1) × OpenCone L.carrier => vec (z.1 0 + a)
    rw [hv]
    exact (Homeomorph.addRight (vec a)).isOpenEmbedding.comp
      (Homeomorph.prodUnique _ _).isOpenEmbedding
  have : CompactSpace τ.link.carrier := inferInstance
  refine (Conical.euclidean 1).str.mem_charts_of_local τ inferInstance hb ?_ fun z => ?_
  · refine ⟨hemb, ⟨⟨τ.map, hemb.continuous⟩, ⟨fun _ => WithUpper.toUpper PUnit.unit,
      continuous_const⟩, fun _ => rfl⟩, rfl, ?_⟩
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ -
    have h : ∀ c : OpenCone τ.link.carrier, c = OpenCone.apex := fun c => Subsingleton.elim _ _
    exact congrArg (fun c => (StratifiedSpace.basicStrat _ τ.link) (x.1, c))
      (Subsingleton.elim x.2 y.2)
  · refine ⟨_, Conical.identityChart_mem_euclidean 1, univ,
      fun w => (w.1 + vec a, OpenCone.apex), fun w => (w.1 - vec a, OpenCone.apex),
      isOpen_univ, mem_univ _, ?_, fun w _ => (congrFun hv w).symm, ?_, fun w _ => ?_⟩
    · exact smoothOn_of_contDiffOn _ _ isOpen_univ (contDiff_id.add contDiff_const).contDiffOn
    · refine (smoothOn_of_contDiffOn _ _ isOpen_univ ?_).mono (subset_univ _)
      exact (contDiff_id.sub contDiff_const).contDiffOn
    · exact (congrFun hv _).trans (sub_add_cancel w.1 (vec a))

/-- The point. -/
abbrev point : ConicallySmoothStratifiedSpace := Conical.euclidean 0

/-- The line. -/
abbrev line : ConicallySmoothStratifiedSpace := Conical.euclidean 1

/-- A chart of a space with discrete points has dimension `0`. -/
theorem dim_eq_zero {K : Type} [TopologicalSpace K] [Subsingleton K] {n : ℕ} {W : Type}
    {f : EuclideanSpace ℝ (Fin n) × OpenCone W → K} (hf : Function.Injective f) : n = 0 := by
  by_contra h
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero h⟩⟩
  obtain ⟨i⟩ := this
  have := congrArg (fun z : EuclideanSpace ℝ (Fin n) × OpenCone W => z.1 i)
    (hf (Subsingleton.elim (f (0, OpenCone.apex))
      (f (EuclideanSpace.single i (1 : ℝ), OpenCone.apex))))
  simp at this

/-- The cylinder on the point is the line, moved by any amount. -/
theorem isOpenCylinderEmbedding_translate (a : ℝ) :
    IsOpenCylinderEmbedding (X := point) (Y := line) fun z => vec (z.1 + a) := by
  refine ⟨?_, fun η hη => ?_, fun _ _ => iff_of_true le_rfl le_rfl⟩
  · have : Unique point.carrier :=
      { default := (0 : EuclideanSpace ℝ (Fin 0))
        uniq := fun x => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _ }
    exact ((Homeomorph.prodUnique ℝ point.carrier).trans
      ((Homeomorph.addRight a).trans ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 1 => ℝ).symm
        |>.toHomeomorph |> (Homeomorph.funUnique (Fin 1) ℝ).symm.trans))).isOpenEmbedding
  · have : Subsingleton point.carrier := inferInstanceAs (Subsingleton (EuclideanSpace ℝ (Fin 0)))
    exact translate_mem_charts a
      (dim_eq_zero (point.str.isOpenEmbedding_map hη).injective) η.str
      (Conical.isEmpty_link_euclidean hη) (point.str.rank_lt_of_mem hη)

/-- The line is the cylinder on the point. -/
theorem isOpenCylinderEmbedding_line :
    IsOpenCylinderEmbedding (X := point) (Y := line) fun z => vec z.1 := by
  simpa using isOpenCylinderEmbedding_translate 0

/-- The cylinder on the empty space embeds everywhere. -/
theorem isOpenCylinderEmbedding_empty (Y : ConicallySmoothStratifiedSpace) :
    IsOpenCylinderEmbedding (X := Conical.emptySpace) (Y := Y) fun z => PEmpty.elim z.2 := by
  have : IsEmpty Conical.emptySpace.carrier := inferInstanceAs (IsEmpty PEmpty)
  refine ⟨.of_continuous_injective_isOpenMap continuous_of_discreteTopology
    (fun x => isEmptyElim x) fun U _ => ?_, fun η hη => ?_, fun z => PEmpty.elim z.2⟩
  · rw [eq_empty_of_isEmpty U, image_empty]
    exact isOpen_empty
  · exact isEmptyElim (η.map (0, OpenCone.apex) : Conical.emptySpace.carrier)

/-- The cubed coordinate is a homeomorphism but no embedding of singular manifolds. -/
theorem not_isOpenCylinderEmbedding_cube :
    ¬ IsOpenCylinderEmbedding (X := point) (Y := line) fun z => vec (z.1 ^ 3) := by
  intro h
  obtain ⟨η, hη, p, -⟩ := point.str.exists_locus_chart (0 : EuclideanSpace ℝ (Fin 0))
  have := Conical.isEmpty_link_euclidean hη
  obtain ⟨d, L, b, f⟩ := η
  have hd : d = 0 := by
    have : Subsingleton point.carrier := inferInstanceAs (Subsingleton (EuclideanSpace ℝ (Fin 0)))
    exact dim_eq_zero (point.str.isOpenEmbedding_map hη).injective
  subst hd
  have hc := h.2.1 _ hη
  -- the change of coordinates from the identity chart is the cube root
  let ψ : BasicChart ConicallySmoothStructure line.toStratifiedSpace :=
    ⟨1, L, b, fun z => vec (z.1 0 ^ 3)⟩
  have hψ : ψ ∈ line.charts := hc
  have : IsEmpty ψ.link.carrier := this
  have hι := Conical.identityChart_mem_euclidean 1
  have hψe := line.str.isOpenEmbedding_map hψ
  have : Nonempty (EuclideanSpace ℝ (Fin ψ.dim) × OpenCone ψ.link.carrier) := ⟨(0, OpenCone.apex)⟩
  let k := fun w : EuclideanSpace ℝ (Fin 1) × OpenCone StratifiedSpace.empty.carrier =>
    Function.invFun ψ.map w.1
  have hk : EqOn (ψ.map ∘ k) (fun w : _ × OpenCone StratifiedSpace.empty.carrier => w.1)
      {w | w.1 ∈ range ψ.map} := fun w hw => Function.invFun_eq hw
  have hopen : IsOpen {w : EuclideanSpace ℝ (Fin 1) × OpenCone StratifiedSpace.empty.carrier |
      w.1 ∈ range ψ.map} := hψe.isOpen_range.preimage continuous_fst
  have hs := contDiffOn_of_smoothOn hopen (smoothOn_transition line.str hι hψ k _ hk)
  set r : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun q => (k (q, OpenCone.apex)).1 with hr
  have hmem : vec 0 ∈ range ψ.map := ⟨(vec 0, OpenCone.apex), by
    show vec ((vec 0) 0 ^ 3) = vec 0
    norm_num [vec]⟩
  have hd : DifferentiableAt ℝ r (vec 0) :=
    ((hs.differentiableOn (by simp)).differentiableAt
      ((hψe.isOpen_range.preimage continuous_id).mem_nhds hmem))
  let g : ℝ → ℝ := fun s => r (vec s) 0
  have hvec : DifferentiableAt ℝ vec 0 := by
    have : vec = fun s : ℝ => s • vec 1 := funext fun s => PiLp.ext fun i => by simp [vec]
    rw [this]
    exact differentiableAt_id.smul_const _
  have hg : DifferentiableAt ℝ g 0 :=
    ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).differentiableAt).comp 0
      (hd.comp 0 hvec)
  have hinv : ∀ t : ℝ, g (t ^ 3) = t := by
    intro t
    have hx : Function.invFun ψ.map (vec (t ^ 3)) = (vec t, OpenCone.apex) :=
      (Function.leftInverse_invFun hψe.injective) (vec t, OpenCone.apex)
    show (Function.invFun ψ.map (vec (t ^ 3))).1 0 = t
    rw [hx]
    rfl
  have hg' : HasDerivAt g (deriv g 0) ((0 : ℝ) ^ 3) := by
    simpa using hg.hasDerivAt
  have h1 : HasDerivAt (g ∘ fun t : ℝ => t ^ 3) (deriv g 0 * (3 * (0 : ℝ) ^ 2)) 0 :=
    HasDerivAt.comp (h := fun t : ℝ => t ^ 3) 0 hg' (by simpa using hasDerivAt_pow 3 (0 : ℝ))
  rw [show (g ∘ fun t : ℝ => t ^ 3) = id from funext hinv] at h1
  simpa using h1.unique (hasDerivAt_id (0 : ℝ))

/-- Two copies of the line laid on one line satisfy the condition on charts. -/
theorem charts_fold :
    ∀ η ∈ (Conical.finiteSet Bool).charts,
      (⟨η.dim + 1, η.link, η.str, fun z => vec (z.1 0)⟩ :
        BasicChart ConicallySmoothStructure line.toStratifiedSpace) ∈ line.charts := by
  intro η hη
  have : IsEmpty η.link.carrier := Conical.isEmpty_link_of_mem hη
  have hd : η.dim = 0 := by
    by_contra h
    let i : Fin η.dim := ⟨0, Nat.pos_of_ne_zero h⟩
    suffices Finite ℕ from not_finite ℕ
    refine Finite.of_injective (β := Bool)
      (fun n : ℕ => (η.map (EuclideanSpace.single i (n : ℝ), OpenCone.apex) : Bool)) fun a c hac => ?_
    have := congrArg (fun z : EuclideanSpace ℝ (Fin η.dim) × OpenCone η.link.carrier => z.1 i)
      (((Conical.finiteSet Bool).str.isOpenEmbedding_map hη).injective hac)
    simpa using this
  have := translate_mem_charts 0 hd η.str (Conical.isEmpty_link_of_mem hη)
    ((Conical.finiteSet Bool).str.rank_lt_of_mem hη)
  simpa using this

/-- Two copies of the line laid on one line are no cylinder embedding. -/
theorem not_isOpenCylinderEmbedding_fold :
    ¬ IsOpenCylinderEmbedding (X := Conical.finiteSet Bool) (Y := line) fun z => vec z.1 :=
  fun h => by
    have : ((0 : ℝ), false) = ((0 : ℝ), true) :=
      h.1.injective (a₁ := ((0 : ℝ), (false : Bool))) (a₂ := ((0 : ℝ), (true : Bool))) rfl
    simp at this

/-- The sum of two lines, each its own stratum. -/
abbrev twoLines : ConicallySmoothStratifiedSpace :=
  ConicallySmoothStratifiedSpace.disjointUnion fun _ : Bool => line

/-- The copy of the line at either of two points, laid on the line of that index. -/
abbrev twoStrata (z : ℝ × (Conical.finiteSet Bool).carrier) : twoLines.carrier :=
  ConicallySmoothStratifiedSpace.pointMk (fun _ : Bool => line) z.2 (vec z.1)

/-- The two copies of the line in two lines satisfy the condition on charts. -/
theorem charts_twoStrata :
    ∀ η ∈ (Conical.finiteSet Bool).charts,
      (⟨η.dim + 1, η.link, η.str,
          fun z => twoStrata (z.1 0, η.map (WithLp.toLp 2 fun i => z.1 i.succ, z.2))⟩ :
        BasicChart ConicallySmoothStructure twoLines.toStratifiedSpace) ∈ twoLines.charts := by
  intro η hη
  have : IsEmpty η.link.carrier := Conical.isEmpty_link_of_mem hη
  have hd : η.dim = 0 := by
    by_contra h
    let i : Fin η.dim := ⟨0, Nat.pos_of_ne_zero h⟩
    suffices Finite ℕ from not_finite ℕ
    refine Finite.of_injective (β := Bool)
      (fun n : ℕ => (η.map (EuclideanSpace.single i (n : ℝ), OpenCone.apex) : Bool)) fun a c hac => ?_
    have := congrArg (fun z : EuclideanSpace ℝ (Fin η.dim) × OpenCone η.link.carrier => z.1 i)
      (((Conical.finiteSet Bool).str.isOpenEmbedding_map hη).injective hac)
    simpa using this
  obtain ⟨d, L, b, f⟩ := η
  subst hd
  have : Subsingleton (OpenCone L.carrier) := inferInstance
  have h0 := ConicallySmoothStratifiedSpace.push_mem_charts (fun _ : Bool => line)
    (f (0, OpenCone.apex)) (translate_mem_charts 0 rfl b (Conical.isEmpty_link_of_mem hη)
      ((Conical.finiteSet Bool).str.rank_lt_of_mem hη))
  refine cast (congrArg (fun m => m ∈ twoLines.charts) ?_) h0
  refine congrArg (fun m => (⟨1, L, b, m⟩ :
    BasicChart ConicallySmoothStructure twoLines.toStratifiedSpace)) (funext fun z => ?_)
  show ConicallySmoothStratifiedSpace.pointMk (fun _ : Bool => line) (f (0, OpenCone.apex))
      (vec (z.1 0 + 0)) = twoStrata (z.1 0, f (WithLp.toLp 2 fun i => z.1 i.succ, z.2))
  have hz : ((WithLp.toLp 2 fun i => z.1 i.succ, z.2) :
      EuclideanSpace ℝ (Fin 0) × OpenCone L.carrier) = (0, OpenCone.apex) :=
    Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  rw [add_zero, hz]

/-- Two points of one stratum give no cylinder embedding in two strata: an isomorphism onto the
image lies over an isomorphism of posets. -/
theorem not_isOpenCylinderEmbedding_twoStrata :
    ¬ IsOpenCylinderEmbedding (X := Conical.finiteSet Bool) (Y := twoLines) twoStrata :=
  fun h => by
    have h1 := (h.2.2 ((0 : ℝ), false) ((0 : ℝ), true)).2 le_rfl
    cases h1

/-- The line over either of two ordered points, laid on that line of two ordered lines. -/
abbrev ordered (z : ℝ × Conical.pointsOrdered.carrier) : Conical.linesOrdered.carrier :=
  Conical.lineMk z.2 (vec z.1)

theorem isOpenEmbedding_ordered : IsOpenEmbedding ordered := by
  refine .of_continuous_injective_isOpenMap ?_ ?_ ?_
  · show Continuous fun z : ℝ × Bool => ordered z
    exact continuous_prod_of_discrete_right.2 fun σ => continuous_sigmaMk.comp
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_id))
  · rintro ⟨t, σ⟩ ⟨u, τ⟩ h
    obtain rfl : σ = τ := congrArg Sigma.fst h
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0)
      (sigma_mk_injective (β := fun _ : Bool => line.carrier) h)
    exact Prod.ext this rfl
  · refine fun U hU => isOpen_sigma_iff.2 fun σ => ?_
    have he : Sigma.mk σ ⁻¹' (ordered '' U) =
        (fun v : EuclideanSpace ℝ (Fin 1) => ((v 0 : ℝ), σ)) ⁻¹' U := by
      ext v
      constructor
      · rintro ⟨⟨t, τ⟩, hz, h⟩
        obtain rfl : τ = σ := congrArg Sigma.fst h
        have hv := sigma_mk_injective (β := fun _ : Bool => line.carrier) h
        rw [← hv]
        exact hz
      · intro hv
        exact ⟨_, hv, congrArg (Sigma.mk σ) (vec_apply v)⟩
    exact (congrArg IsOpen he).mpr
      (hU.preimage ((PiLp.continuous_apply 2 _ 0).prodMk continuous_const))

theorem charts_ordered :
    ∀ η ∈ Conical.pointsOrdered.charts,
      (⟨η.dim + 1, η.link, η.str,
          fun z => ordered (z.1 0, η.map (WithLp.toLp 2 fun i => z.1 i.succ, z.2))⟩ :
        BasicChart ConicallySmoothStructure Conical.linesOrdered.toStratifiedSpace) ∈
        Conical.linesOrdered.charts := by
  intro η hη
  have hinj := (Conical.pointsOrdered.str.isOpenEmbedding_map hη).injective
  have : Inhabited (EuclideanSpace ℝ (Fin η.dim)) := ⟨0⟩
  have : IsEmpty η.link.carrier :=
    Conical.isEmpty_link (K := Bool) (fun z => η.map z) hinj
  have hd : η.dim = 0 := by
    by_contra h
    let i : Fin η.dim := ⟨0, Nat.pos_of_ne_zero h⟩
    suffices Finite ℕ from not_finite ℕ
    refine Finite.of_injective (β := Bool)
      (fun n : ℕ => (η.map (EuclideanSpace.single i (n : ℝ), OpenCone.apex) : Bool)) fun a c hac => ?_
    have := congrArg (fun z : EuclideanSpace ℝ (Fin η.dim) × OpenCone η.link.carrier => z.1 i)
      (hinj hac)
    simpa using this
  have hlt := Conical.pointsOrdered.str.rank_lt_of_mem hη
  obtain ⟨d, L, a, f⟩ := η
  subst hd
  have h0 := Conical.identityChart_mem_linesOrdered (f (0, OpenCone.apex)) a this hlt
  refine cast (congrArg (fun m => m ∈ Conical.linesOrdered.charts) ?_) h0
  refine congrArg (fun m => (⟨1, L, a, m⟩ :
    BasicChart ConicallySmoothStructure Conical.linesOrdered.toStratifiedSpace)) (funext fun z => ?_)
  have : Subsingleton (OpenCone L.carrier) := inferInstance
  have hz : ((WithLp.toLp 2 fun i => z.1 i.succ, z.2) :
      EuclideanSpace ℝ (Fin 0) × OpenCone L.carrier) = (0, OpenCone.apex) :=
    Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  show Conical.lineMk (f (0, OpenCone.apex)) z.1 = ordered (z.1 0, _)
  rw [hz, ordered, vec_apply]

/-- The cylinder on two ordered points is two lines ordered in the same way. -/
theorem isOpenCylinderEmbedding_ordered :
    IsOpenCylinderEmbedding (X := Conical.pointsOrdered) (Y := Conical.linesOrdered) ordered :=
  ⟨isOpenEmbedding_ordered, charts_ordered, fun _ _ => Iff.rfl⟩

/-- The lower line laid over the upper point is no cylinder: the order of strata is reversed. -/
theorem not_isOpenCylinderEmbedding_inverse :
    ¬ IsOpenCylinderEmbedding (X := Conical.pointsOrdered) (Y := Conical.linesOrdered)
      fun z => Conical.lineMk (!z.2) (vec z.1) :=
  fun h => absurd ((h.2.2 ((0 : ℝ), false) ((0 : ℝ), true)).2 (show (false : Bool) ≤ true by decide))
    (show ¬ ((true : Bool) ≤ false) by decide)

/-- The first coordinate and the others. -/
def splitFirst (d : ℕ) :
    EuclideanSpace ℝ (Fin (d + 1)) ≃ₜ ℝ × EuclideanSpace ℝ (Fin d) where
  toFun p := (p 0, WithLp.toLp 2 fun i => p i.succ)
  invFun q := WithLp.toLp 2 (Fin.cons q.1 fun i => q.2 i)
  left_inv p := PiLp.ext fun i => by
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  right_inv q := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem contDiff_splitFirst (d : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (splitFirst d) :=
  (contDiff_piLp_apply 2).prodMk (contDiff_euclidean.2 fun _ => contDiff_piLp_apply 2)

theorem contDiff_splitFirst_symm (d : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (splitFirst d).symm := by
  refine contDiff_euclidean.2 fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [splitFirst] using contDiff_fst
  · simpa [splitFirst, Function.comp_def] using (contDiff_piLp_apply 2).comp contDiff_snd

/-- The cylinder on `ℝᵐ` is `ℝᵐ⁺¹`, by any linear isomorphism. -/
theorem isOpenCylinderEmbedding_euclidean {m : ℕ}
    (e : (ℝ × EuclideanSpace ℝ (Fin m)) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1))) :
    IsOpenCylinderEmbedding (X := Conical.euclidean m) (Y := Conical.euclidean (m + 1))
      fun z => e z := by
  refine ⟨e.toHomeomorph.isOpenEmbedding, fun η hη => ?_, fun _ _ => iff_of_true le_rfl le_rfl⟩
  have hι := Conical.identityChart_mem_euclidean m
  have : IsEmpty η.link.carrier := Conical.isEmpty_link_euclidean hη
  have hηe := (Conical.euclidean m).str.isOpenEmbedding_map hη
  have : CompactSpace η.link.carrier := inferInstance
  have hb : η.str.1 < 1 := (Conical.euclidean m).str.rank_lt_of_mem hη
  let f : EuclideanSpace ℝ (Fin η.dim) → EuclideanSpace ℝ (Fin m) :=
    fun p => η.map (p, OpenCone.apex)
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := contDiffOn_univ.1 (contDiffOn_of_smoothOn isOpen_univ
    (smoothOn_transition (Conical.euclidean m).str hη hι (fun z => (η.map z, OpenCone.apex)) univ
      fun z _ => rfl))
  let n₀ : EuclideanSpace ℝ (Fin η.dim) × OpenCone η.link.carrier := (0, OpenCone.apex)
  have : Nonempty (EuclideanSpace ℝ (Fin η.dim) × OpenCone η.link.carrier) := ⟨n₀⟩
  let r : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin η.dim) :=
    fun x => (Function.invFun η.map x).1
  have hU : IsOpen {w : EuclideanSpace ℝ (Fin m) × OpenCone StratifiedSpace.empty.carrier |
      w.1 ∈ range η.map} :=
    (hηe.isOpen_range : IsOpen (X := EuclideanSpace ℝ (Fin m)) (range η.map)).preimage continuous_fst
  have hr : ContDiffOn ℝ (⊤ : ℕ∞) r (range η.map) :=
    (contDiffOn_of_smoothOn hU
      (smoothOn_transition (Conical.euclidean m).str hι hη
        (fun w => Function.invFun η.map w.1) {w | w.1 ∈ range η.map}
        fun w hw => Function.invFun_eq hw)).congr fun _ _ => rfl
  let τ : BasicChart ConicallySmoothStructure (Conical.euclidean (m + 1)).toStratifiedSpace :=
    ⟨η.dim + 1, η.link, η.str,
      fun z => e (z.1 0, η.map (WithLp.toLp 2 fun i => z.1 i.succ, z.2))⟩
  have : IsEmpty τ.link.carrier := ‹IsEmpty η.link.carrier›
  have hτ : τ.map = e ∘ Prod.map id η.map ∘
      (Homeomorph.prodAssoc ℝ _ _ : _ ≃ₜ ℝ × (EuclideanSpace ℝ (Fin η.dim) × _)) ∘
        Prod.map (splitFirst η.dim) id := rfl
  have hemb : IsOpenEmbedding τ.map := by
    rw [hτ]
    exact e.toHomeomorph.isOpenEmbedding.comp ((IsOpenEmbedding.id.prodMap hηe).comp
      ((Homeomorph.prodAssoc _ _ _).isOpenEmbedding.comp
        ((splitFirst η.dim).isOpenEmbedding.prodMap IsOpenEmbedding.id)))
  have hin : ∀ v, (e.symm (τ.map v)).2 ∈ range η.map := fun v =>
    ⟨(WithLp.toLp 2 fun i => v.1 i.succ, v.2),
      (congrArg Prod.snd (e.symm_apply_apply
        (v.1 0, η.map (WithLp.toLp 2 fun i => v.1 i.succ, v.2)))).symm⟩
  refine (Conical.euclidean (m + 1)).str.mem_charts_of_local τ inferInstance
    hb
    ⟨hemb, ⟨⟨τ.map, hemb.continuous⟩, ⟨fun _ => WithUpper.toUpper PUnit.unit, continuous_const⟩,
      fun _ => rfl⟩, rfl, ?_⟩ fun z => ?_
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ -
    exact congrArg (fun c => (StratifiedSpace.basicStrat _ τ.link) (x.1, c))
      (Subsingleton.elim x.2 y.2)
  refine ⟨_, Conical.identityChart_mem_euclidean (m + 1), univ,
    fun w => (τ.map w, OpenCone.apex),
    fun w => ((splitFirst η.dim).symm ((e.symm w.1).1, r (e.symm w.1).2), OpenCone.apex),
    isOpen_univ, mem_univ _, ?_, fun _ _ => rfl, ?_, ?_⟩
  · refine smoothOn_of_contDiffOn _ _ isOpen_univ (ContDiff.contDiffOn ?_)
    exact e.contDiff.comp ((contDiff_fst.prodMk (hf.comp contDiff_snd)).comp
      (contDiff_splitFirst η.dim))
  · refine smoothOn_of_contDiffOn _ _ ((hemb.isOpenMap _ isOpen_univ).preimage continuous_fst) ?_
    exact (contDiff_splitFirst_symm η.dim).comp_contDiffOn
      ((e.symm.contDiff.fst.contDiffOn).prodMk
        (hr.comp e.symm.contDiff.snd.contDiffOn fun w hw => by
          obtain ⟨v, -, hv⟩ := hw
          have hv2 : τ.map v = w := hv
          exact hv2 ▸ hin v))
  · rintro w ⟨v, -, hv⟩
    have hv' : τ.map v = w.1 := hv
    have hw : (e.symm w.1).2 ∈ range η.map := hv' ▸ hin v
    have h1 := Function.invFun_eq hw
    show τ.map (_, _) = w.1
    show e (_, η.map (_, _)) = w.1
    rw [← e.apply_symm_apply w.1]
    refine congrArg e (Prod.ext ?_ ?_)
    · simp [splitFirst]
    · refine Eq.trans (congrArg η.map (Prod.ext ?_ (Subsingleton.elim _ _))) h1
      simp [splitFirst, r]

/-- The point with coordinates `t` and `s` in the plane. -/
def planePoint (t s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![t, s]

/-- The coordinates of `ℝ × ℝ¹` as coordinates of the plane. -/
def planeEquiv : (ℝ × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z => planePoint z.1 (z.2 0)
      map_add' := fun z w => PiLp.ext fun i => by fin_cases i <;> simp [planePoint]
      map_smul' := fun c z => PiLp.ext fun i => by fin_cases i <;> simp [planePoint]
      invFun := fun p => (p 0, vec (p 1))
      left_inv := fun z => Prod.ext (by simp [planePoint]) (PiLp.ext fun i => by
        rw [Subsingleton.elim i 0]
        simp [planePoint, vec])
      right_inv := fun p => PiLp.ext fun i => by fin_cases i <;> simp [planePoint, vec] }

/-- The cylinder on the line is the plane, the first coordinate being that of the line, and the
order of the coordinates does not matter. -/
theorem isOpenCylinderEmbedding_plane :
    IsOpenCylinderEmbedding (X := line) (Y := Conical.euclidean 2)
        (fun z : ℝ × EuclideanSpace ℝ (Fin 1) => planePoint z.1 (z.2 0)) ∧
      IsOpenCylinderEmbedding (X := line) (Y := Conical.euclidean 2)
        fun z : ℝ × EuclideanSpace ℝ (Fin 1) => planePoint (z.2 0) z.1 := by
  refine ⟨isOpenCylinderEmbedding_euclidean planeEquiv, ?_⟩
  have h : (fun z : ℝ × EuclideanSpace ℝ (Fin 1) => planePoint (z.2 0) z.1) =
      planeEquiv.trans
        (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 2) 1)).toContinuousLinearEquiv :=
    funext fun z => PiLp.ext fun i => by fin_cases i <;> simp [planeEquiv, planePoint]
  rw [h]
  exact isOpenCylinderEmbedding_euclidean _

/-- The image of a cylinder is open. -/
theorem isOpen_range {X Y : ConicallySmoothStratifiedSpace} {φ : ℝ × X.carrier → Y.carrier}
    (h : IsOpenCylinderEmbedding φ) : IsOpen (range φ) :=
  h.1.isOpen_range

/-- Every point of a cylinder lies in a chart of the target inside the image. -/
theorem exists_chart {X Y : ConicallySmoothStratifiedSpace} {φ : ℝ × X.carrier → Y.carrier}
    (h : IsOpenCylinderEmbedding φ) (z : ℝ × X.carrier) :
    ∃ χ ∈ Y.charts, 0 < χ.dim ∧ φ z ∈ range χ.map ∧ range χ.map ⊆ range φ := by
  obtain ⟨η, hη, p, hp⟩ := X.str.exists_locus_chart z.2
  refine ⟨_, h.2.1 η hη, Nat.succ_pos _,
    ⟨(WithLp.toLp 2 (Fin.cons z.1 fun i => p i), OpenCone.apex), ?_⟩, ?_⟩
  · show φ (_, _) = φ z
    refine congrArg φ (Prod.ext ?_ ?_)
    · simp
    · simpa using hp
  · rintro _ ⟨w, rfl⟩
    exact ⟨_, rfl⟩

/-- A smooth change of the coordinates of the cone-locus of a chart gives a chart. -/
theorem diffeo_mem_charts {X : StratifiedSpace.{0}} (a : ConicallySmoothStructure X) {n : ℕ}
    {L : StratifiedSpace.{0}} {b : ConicallySmoothStructure L}
    {f : EuclideanSpace ℝ (Fin n) × OpenCone L.carrier → X.carrier}
    (hf : (⟨n, L, b, f⟩ : BasicChart ConicallySmoothStructure X) ∈ a.charts)
    (e : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n))
    (he : ContDiff ℝ (⊤ : ℕ∞) e) (he' : ContDiff ℝ (⊤ : ℕ∞) e.symm) :
    (⟨n, L, b, fun z => f (e z.1, z.2)⟩ : BasicChart ConicallySmoothStructure X) ∈ a.charts := by
  have := a.compactSpace_link hf
  have hL : CompactSpace L.carrier := this
  have ho : IsOpenEmbedding fun z : EuclideanSpace ℝ (Fin n) × OpenCone L.carrier =>
      (e z.1, z.2) := (e.prodCongr (.refl _)).isOpenEmbedding
  refine a.comp_mem_charts hf n b hL (a.rank_lt_of_mem hf)
    (fun z => (e z.1, z.2)) ((a.isStratifiedOpenEmbedding_map hf).comp ⟨ho, ⟨⟨_, ho.continuous⟩,
      ContinuousMap.id _, fun _ => rfl⟩, rfl, fun _ _ _ _ h => h⟩)
    ⟨ho, Conical.smoothOn_base b isOpen_univ he.contDiffOn (mapsTo_univ _ _), fun h hh =>
      (Conical.smoothOn_base b isOpen_univ he'.contDiffOn (mapsTo_univ _ _)).congr fun y hy => ?_⟩
  obtain ⟨z, rfl⟩ := hy
  simpa using hh z

/-- A chart composed with a linear change of the coordinates of its cone-locus is a chart. -/
theorem linear_mem_charts {X : StratifiedSpace.{0}} (a : ConicallySmoothStructure X) {n : ℕ}
    {L : StratifiedSpace.{0}} {b : ConicallySmoothStructure L}
    {f : EuclideanSpace ℝ (Fin n) × OpenCone L.carrier → X.carrier}
    (hf : (⟨n, L, b, f⟩ : BasicChart ConicallySmoothStructure X) ∈ a.charts)
    (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    (⟨n, L, b, fun z => f (e z.1, z.2)⟩ : BasicChart ConicallySmoothStructure X) ∈ a.charts :=
  diffeo_mem_charts a hf e.toHomeomorph e.contDiff e.symm.contDiff

/-- Where the coordinate of the line stands among the coordinates of a chart does not matter: a
cylinder embedding is the same with the line taken as the last coordinate, or in any place. -/
theorem isOpenCylinderEmbedding_iff_perm {X Y : ConicallySmoothStratifiedSpace}
    (φ : ℝ × X.carrier → Y.carrier) (σ : ∀ n : ℕ, Fin (n + 1) ≃ Fin (n + 1)) :
    IsOpenCylinderEmbedding φ ↔ IsOpenEmbedding φ ∧ (∀ η ∈ X.charts,
      (⟨η.dim + 1, η.link, η.str, fun z =>
          φ (z.1 (σ η.dim 0), η.map (WithLp.toLp 2 fun i => z.1 (σ η.dim i.succ), z.2))⟩ :
        BasicChart ConicallySmoothStructure Y.toStratifiedSpace) ∈ Y.charts) ∧
      ∀ z z' : ℝ × X.carrier,
        Y.toStratifiedSpace.strat (φ z) ≤ Y.toStratifiedSpace.strat (φ z') ↔
          X.toStratifiedSpace.strat z.2 ≤ X.toStratifiedSpace.strat z'.2 := by
  let e : ∀ n, EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) := fun n =>
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (σ n).symm).toContinuousLinearEquiv
  have key : ∀ n (v : EuclideanSpace ℝ (Fin (n + 1))) i, e n v i = v (σ n i) := fun n v i => by
    simp [e]
  refine and_congr_right fun _ => and_congr_left' (forall₂_congr fun η _ => ⟨fun h => ?_, fun h => ?_⟩)
  · have := linear_mem_charts Y.str h (e η.dim)
    simpa only [key] using! this
  · have := linear_mem_charts Y.str h (e η.dim).symm
    have key' : ∀ v i, (e η.dim).symm v (σ η.dim i) = v i := fun v i => by
      rw [← key, ContinuousLinearEquiv.apply_symm_apply]
    simpa only [key'] using! this

/-- With the line as the last coordinate the notion is the same. -/
theorem isOpenCylinderEmbedding_iff_last {X Y : ConicallySmoothStratifiedSpace}
    (φ : ℝ × X.carrier → Y.carrier) :
    IsOpenCylinderEmbedding φ ↔ IsOpenEmbedding φ ∧ (∀ η ∈ X.charts,
      (⟨η.dim + 1, η.link, η.str, fun z =>
          φ (z.1 (Fin.last η.dim), η.map (WithLp.toLp 2 fun i => z.1 i.castSucc, z.2))⟩ :
        BasicChart ConicallySmoothStructure Y.toStratifiedSpace) ∈ Y.charts) ∧
      ∀ z z' : ℝ × X.carrier,
        Y.toStratifiedSpace.strat (φ z) ≤ Y.toStratifiedSpace.strat (φ z') ↔
          X.toStratifiedSpace.strat z.2 ≤ X.toStratifiedSpace.strat z'.2 := by
  have h := isOpenCylinderEmbedding_iff_perm φ fun n => (finRotate (n + 1)).symm
  have h₀ : ∀ n : ℕ, (finRotate (n + 1)).symm 0 = Fin.last n := fun n =>
    (Equiv.symm_apply_eq _).2 finRotate_last.symm
  have h₁ : ∀ (n : ℕ) (i : Fin n), (finRotate (n + 1)).symm i.succ = i.castSucc := fun n i =>
    (Equiv.symm_apply_eq _).2 (by simp)
  simpa only [h₀, h₁] using h

/-! ### Isomorphisms onto open images -/

open IsOpenCylinderEmbedding (lineChart lineChart_map_cons)

/-- An isomorphism of the product with the line onto an open image, said without membership in the
atlas of the target: an open embedding of spaces, an order isomorphism of the strata met, and
changes to and from the charts of the target that are conically smooth, whatever the depths. -/
def IsIsomorphismOntoImage {X Y : ConicallySmoothStratifiedSpace}
    (φ : ℝ × X.carrier → Y.carrier) : Prop :=
  IsOpenEmbedding φ ∧
    (∀ z z' : ℝ × X.carrier,
      Y.toStratifiedSpace.strat (φ z) ≤ Y.toStratifiedSpace.strat (φ z') ↔
        X.toStratifiedSpace.strat z.2 ≤ X.toStratifiedSpace.strat z'.2) ∧
    ∀ η ∈ X.charts, ∀ ψ ∈ Y.charts,
      (∀ k U, EqOn (ψ.map ∘ k) (lineChart φ η).map U →
        conicallySmoothLevel.SmoothOn η.str ψ.str (EuclideanSpace ℝ (Fin (η.dim + 1)))
          (EuclideanSpace ℝ (Fin ψ.dim)) U k) ∧
      ∀ k U, EqOn ((lineChart φ η).map ∘ k) ψ.map U →
        conicallySmoothLevel.SmoothOn ψ.str η.str (EuclideanSpace ℝ (Fin ψ.dim))
          (EuclideanSpace ℝ (Fin (η.dim + 1))) U k

/-- A cylinder embedding is an isomorphism onto its open image. -/
theorem isIsomorphismOntoImage_of_cylinder {X Y : ConicallySmoothStratifiedSpace}
    {φ : ℝ × X.carrier → Y.carrier} (h : IsOpenCylinderEmbedding φ) : IsIsomorphismOntoImage φ :=
  ⟨h.1, h.2.2, fun η hη _ hψ =>
    ⟨fun k U hk => smoothOn_transition Y.str (h.2.1 η hη) hψ k U hk,
      fun k U hk => smoothOn_transition Y.str hψ (h.2.1 η hη) k U hk⟩⟩

/-- The stratum of a point of an isomorphic image depends on the point of the base only. -/
theorem strat_eq_of_isomorphism {X Y : ConicallySmoothStratifiedSpace}
    {φ : ℝ × X.carrier → Y.carrier} (h : IsIsomorphismOntoImage φ) {z z' : ℝ × X.carrier}
    (hz : X.toStratifiedSpace.strat z.2 = X.toStratifiedSpace.strat z'.2) :
    Y.toStratifiedSpace.strat (φ z) = Y.toStratifiedSpace.strat (φ z') :=
  ((h.2.1 z z').2 hz.le).antisymm ((h.2.1 z' z).2 hz.ge)

/-- A product of charts of an isomorphism is a chart as soon as it lies over a map of posets and
its link is less deep than the target. -/
theorem lineChart_mem_of_isomorphism {X Y : ConicallySmoothStratifiedSpace}
    {φ : ℝ × X.carrier → Y.carrier} (h : IsIsomorphismOntoImage φ)
    {η : BasicChart ConicallySmoothStructure X.toStratifiedSpace} (hη : η ∈ X.charts)
    (G : C(WithUpper (WithBot η.link.poset), WithUpper Y.toStratifiedSpace.poset))
    (hG : ∀ (t : ℝ) z, Y.toStratifiedSpace.strat (φ (t, η.map z)) =
      G (η.link.openConeStrat z.2))
    (hr : η.str.1 < Y.str.1) : lineChart φ η ∈ Y.charts := by
  obtain ⟨hηe, F, hF, hFi⟩ := X.str.isStratifiedOpenEmbedding_map hη
  have he : IsOpenEmbedding (lineChart φ η).map :=
    h.1.comp ((IsOpenEmbedding.id.prodMap hηe).comp ((Homeomorph.prodAssoc _ _ _).isOpenEmbedding.comp
      ((splitFirst η.dim).isOpenEmbedding.prodMap IsOpenEmbedding.id)))
  refine Y.str.mem_charts_of_compatible (lineChart φ η) (X.str.compactSpace_link hη) hr
    ⟨he, ⟨⟨_, he.continuous⟩, G, fun x => hG _ _⟩, rfl, ?_⟩
    (fun ψ hψ => (h.2.2 η hη ψ hψ).1) fun ψ hψ => (h.2.2 η hη ψ hψ).2
  rintro _ ⟨⟨v, c⟩, rfl⟩ _ ⟨⟨v', c'⟩, rfl⟩ hcc
  have hc : ∀ d : OpenCone η.link.carrier, X.toStratifiedSpace.strat (η.map (0, d)) =
      F.base (η.link.openConeStrat d) := fun d => by
    rw [← hF]
    exact F.comm (0, d)
  have hY : Y.toStratifiedSpace.strat (φ (0, η.map (0, c))) =
      Y.toStratifiedSpace.strat (φ (0, η.map (0, c'))) :=
    (hG 0 (0, c)).trans (hcc.trans (hG 0 (0, c')).symm)
  exact hFi ⟨(0, c), rfl⟩ ⟨(0, c'), rfl⟩
    ((hc c).symm.trans ((((h.2.1 _ _).1 hY.le).antisymm ((h.2.1 _ _).1 hY.ge)).trans (hc c')))

/-- Where the link of a chart meets all the values of its poset, nothing but the isomorphism is
needed: the product of the chart with the line is a chart of the target. -/
theorem lineChart_mem_of_surjective_link {X Y : ConicallySmoothStratifiedSpace}
    {φ : ℝ × X.carrier → Y.carrier} (h : IsIsomorphismOntoImage φ)
    {η : BasicChart ConicallySmoothStructure X.toStratifiedSpace} (hη : η ∈ X.charts)
    (hs : Function.Surjective η.link.strat) : lineChart φ η ∈ Y.charts := by
  have := X.str.compactSpace_link hη
  obtain ⟨-, F, hF, hFi⟩ := X.str.isStratifiedOpenEmbedding_map hη
  have hsc := η.link.surjective_openConeStrat hs
  choose c hc using hsc
  have : Finite η.link.poset := by
    refine Set.finite_univ_iff.1 ((η.str.finite_range_strat.image WithUpper.ofUpper).subset ?_)
    intro q _
    obtain ⟨z, hz⟩ := hs (WithUpper.toUpper q)
    exact ⟨_, mem_range_self z, congrArg WithUpper.ofUpper hz⟩
  have : Finite (WithBot η.link.poset) := inferInstanceAs (Finite (Option η.link.poset))
  have hX : ∀ z, X.toStratifiedSpace.strat (η.map z) = F.base (η.link.openConeStrat z.2) :=
    fun z => by rw [← hF]; exact F.comm z
  let g := fun w => Y.toStratifiedSpace.strat (φ (0, η.map (0, c w)))
  have hmono : Monotone g := fun u v huv => (h.2.1 _ _).2 (by
    rw [hX, hX, hc, hc]
    exact monotone_of_continuous_withUpper F.base.continuous huv)
  have hinj : Function.Injective g := fun u v huv => by
    have hle := ((h.2.1 _ _).1 huv.le).antisymm ((h.2.1 _ _).1 huv.ge)
    rw [hX, hX, hc, hc] at hle
    exact hFi ⟨(0, c u), hc u⟩ ⟨(0, c v), hc v⟩ hle
  refine lineChart_mem_of_isomorphism h hη ⟨g, continuous_of_monotone_of_finite hmono⟩
    (fun t z => strat_eq_of_isomorphism h (by rw [hX, hX, hc]))
    (η.str.rank_lt_of_strictMono (ne_top_of_lt (X.str.rank_lt_of_mem hη)) Y.str.2.hasRank
      (u := fun w => WithUpper.ofUpper (g (WithUpper.toUpper w))) ?_)
  exact Monotone.strictMono_of_injective (fun u v huv => hmono huv)
    fun u v huv => WithUpper.toUpper.injective (hinj (WithUpper.ofUpper.injective huv))

/-- Values of posets that no point takes do not matter for being a cylinder: every isomorphism
onto an open image is a cylinder embedding of some singular manifold on the same points, with the
strata compared in the same way. -/
theorem exists_cylinder_of_isomorphism {X Y : ConicallySmoothStratifiedSpace}
    {φ : ℝ × X.carrier → Y.carrier} (h : IsIsomorphismOntoImage φ) :
    ∃ (H : ConicallySmoothStratifiedSpace) (e : X.carrier ≃ₜ H.carrier),
      IsOpenCylinderEmbedding (X := H) (Y := Y) (fun z => φ (z.1, e.symm z.2)) ∧
        ∀ x x', H.toStratifiedSpace.strat (e x) ≤ H.toStratifiedSpace.strat (e x') ↔
          X.toStratifiedSpace.strat x ≤ X.toStratifiedSpace.strat x' := by
  have hcov : ∀ x : X.carrier, ∃ (n : ℕ) (L : StratifiedSpace.{0})
      (a : ConicallySmoothStructure L) (σ : EuclideanSpace ℝ (Fin n) × OpenCone L.carrier →
        X.carrier), Y.IsSliceChart φ n L a σ ∧ x ∈ range σ := by
    intro x
    obtain ⟨η₀, hη₀, hx⟩ := X.str.exists_mem_range_map x
    obtain ⟨η, hη, hs, hr⟩ := X.str.exists_chart_surjective hη₀
    exact ⟨η.dim, η.link, η.str, η.map,
      ⟨X.str.isOpenEmbedding_map hη, lineChart_mem_of_surjective_link h hη hs⟩, hr.symm ▸ hx⟩
  exact ⟨ConicallySmoothStratifiedSpace.slice hcov h.1, Homeomorph.refl _,
    ConicallySmoothStratifiedSpace.isOpenCylinderEmbedding_slice hcov h.1,
    fun x x' => h.2.1 (0, x) (0, x')⟩

/-- When every value of the finite poset of `X` is taken, a cylinder embedding is exactly an
isomorphism of the product with the line onto an open image. -/
theorem isOpenCylinderEmbedding_iff_isomorphism {X Y : ConicallySmoothStratifiedSpace}
    [Finite X.toStratifiedSpace.poset] (hX : Function.Surjective X.toStratifiedSpace.strat)
    (φ : ℝ × X.carrier → Y.carrier) :
    IsOpenCylinderEmbedding φ ↔ IsIsomorphismOntoImage φ := by
  refine ⟨isIsomorphismOntoImage_of_cylinder, fun h => ⟨h.1, fun η hη => ?_, h.2.1⟩⟩
  obtain ⟨-, F, hF, -⟩ := X.str.isStratifiedOpenEmbedding_map hη
  choose x hx using hX
  let g := fun p => Y.toStratifiedSpace.strat (φ (0, x p))
  have hmono : Monotone g := fun p q hpq => (h.2.1 _ _).2 (by rw [hx, hx]; exact hpq)
  have hinj : Function.Injective g := fun p q hpq => by
    have hle := ((h.2.1 _ _).1 hpq.le).antisymm ((h.2.1 _ _).1 hpq.ge)
    rwa [hx, hx] at hle
  have hstrict : StrictMono fun p => WithUpper.ofUpper (g (WithUpper.toUpper p)) :=
    Monotone.strictMono_of_injective (fun p q hpq => hmono hpq)
      fun p q hpq => WithUpper.toUpper.injective (hinj (WithUpper.ofUpper.injective hpq))
  have hrank : X.str.1 ≤ Y.str.1 := X.str.2.hasRank.le_of_strictMono Y.str.2.hasRank hstrict
  refine lineChart_mem_of_isomorphism h hη
    ((⟨g, continuous_of_monotone_of_finite hmono⟩ : C(_, _)).comp F.base) (fun t z => ?_)
    ((X.str.rank_lt_of_mem hη).trans_le hrank)
  refine strat_eq_of_isomorphism h ?_
  show X.toStratifiedSpace.strat (η.map z) = X.toStratifiedSpace.strat (x _)
  rw [hx, ← hF]
  exact F.comm z

/-- The lower point of two ordered points, whose poset keeps the upper value, taken by no point. -/
abbrev lowerPoint : ConicallySmoothStratifiedSpace :=
  haveI : ParacompactSpace ({(false : Bool)} : Set Conical.pointsOrdered.carrier) :=
    inferInstanceAs (ParacompactSpace ({false} : Set Bool))
  Conical.pointsOrdered.openSubspace (U := ({(false : Bool)} : Set Conical.pointsOrdered.carrier))
    (show IsOpen ({false} : Set Bool) from isOpen_discrete _)

/-- The cylinder on the lower point is isomorphic to the line, though `lowerPoint` has a chart
whose empty link is deeper than the links of the line. -/
theorem isIsomorphismOntoImage_lowerPoint :
    IsIsomorphismOntoImage (X := lowerPoint) (Y := line) fun z => vec z.1 := by
  have : Subsingleton lowerPoint.carrier :=
    ⟨fun a c => Subtype.ext ((show a.1 = (false : Bool) from a.2).trans c.2.symm)⟩
  have : Nonempty lowerPoint.carrier := ⟨⟨(false : Bool), rfl⟩⟩
  have : Unique lowerPoint.carrier := uniqueOfSubsingleton (Classical.arbitrary _)
  refine ⟨((Homeomorph.prodUnique ℝ lowerPoint.carrier).trans
      ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 1 => ℝ).symm.toHomeomorph
        |> (Homeomorph.funUnique (Fin 1) ℝ).symm.trans)).isOpenEmbedding,
    fun z z' => iff_of_true le_rfl (by rw [Subsingleton.elim z.2 z'.2]), fun η hη ψ hψ => ?_⟩
  have hinj := (lowerPoint.str.isOpenEmbedding_map hη).injective
  have : Inhabited (EuclideanSpace ℝ (Fin η.dim)) := ⟨0⟩
  have : IsEmpty η.link.carrier := Conical.isEmpty_link (K := lowerPoint.carrier)
    (fun z => η.map z) hinj
  have hd : η.dim = 0 := dim_eq_zero hinj
  obtain ⟨d, L, b, f⟩ := η
  subst hd
  have : Subsingleton (OpenCone L.carrier) := inferInstance
  let τ : EuclideanSpace ℝ (Fin 1) × OpenCone L.carrier → EuclideanSpace ℝ (Fin 1) :=
    fun z => vec (z.1 0)
  have hτ : ∀ z, τ z = z.1 := fun z => vec_apply z.1
  have hτi : Function.Injective τ := fun a c h =>
    Prod.ext ((hτ a).symm.trans (h.trans (hτ c))) (Subsingleton.elim _ _)
  have hι := Conical.identityChart_mem_euclidean 1
  have : Nonempty (EuclideanSpace ℝ (Fin ψ.dim) × OpenCone ψ.link.carrier) :=
    ⟨(0, OpenCone.apex)⟩
  refine ⟨fun k U hk => ?_, fun k U hk => ?_⟩
  · have hψi := (line.str.isOpenEmbedding_map hψ).injective
    have hid : conicallySmoothLevel.SmoothOn b (toStructure 1 Conical.emptyLink₁)
        (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) univ
        fun z => (τ z, OpenCone.apex) :=
      smoothOn_of_contDiffOn _ _ isOpen_univ
        (contDiffOn_id.congr fun p _ => hτ (p, OpenCone.apex))
    refine ((smoothOn_transition line.str hι hψ (fun w => Function.invFun ψ.map w.1)
      {w | w.1 ∈ range ψ.map} fun w hw => Function.invFun_eq hw).comp (hid.mono (subset_univ U))
      fun z hz => ⟨k z, hk hz⟩).congr fun z hz => hψi ((hk hz).trans ?_)
    exact (Function.invFun_eq (⟨k z, hk hz⟩ : ∃ y, ψ.map y = τ z)).symm
  · have hid : conicallySmoothLevel.SmoothOn (toStructure 1 Conical.emptyLink₁) b
        (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) univ
        fun w => (w.1, OpenCone.apex) :=
      smoothOn_of_contDiffOn _ _ isOpen_univ contDiffOn_id
    refine ((hid.comp (smoothOn_transition line.str hψ hι (fun z => (ψ.map z, OpenCone.apex)) U
      fun z _ => rfl) (mapsTo_univ _ _))).congr fun z hz => hτi ((hk hz).trans ?_)
    exact (hτ (ψ.map z, OpenCone.apex)).symm

/-- The value that no point takes counts in the depth: the cylinder on the lower point is no
cylinder embedding in the line as it stands, as the line has no chart with that link. -/
theorem not_isOpenCylinderEmbedding_lowerPoint :
    ¬ IsOpenCylinderEmbedding (X := lowerPoint) (Y := line) fun z => vec z.1 := by
  intro h
  have : ParacompactSpace (∅ : Set point.carrier) := inferInstance
  let L : ConicallySmoothStratifiedSpace :=
    point.openSubspace (U := (∅ : Set point.carrier)) isOpen_empty
  have hL : IsEmpty L.carrier := inferInstanceAs (IsEmpty (∅ : Set point.carrier))
  have hLc : CompactSpace L.carrier := inferInstance
  obtain ⟨β, hβ, hβd, hβe, hβm⟩ := Conical.exists_pointChart_ordered false
  let τ : BasicChart ConicallySmoothStructure Conical.pointsOrdered.toStratifiedSpace :=
    ⟨0, L.toStratifiedSpace, L.str, fun _ => false⟩
  have : IsEmpty τ.link.carrier := hL
  have : Subsingleton (EuclideanSpace ℝ (Fin τ.dim) × OpenCone τ.link.carrier) :=
    inferInstanceAs (Subsingleton (EuclideanSpace ℝ (Fin 0) × OpenCone L.carrier))
  have : Subsingleton (EuclideanSpace ℝ (Fin β.dim)) := by rw [hβd]; infer_instance
  have : Subsingleton (EuclideanSpace ℝ (Fin β.dim) × OpenCone β.link.carrier) := inferInstance
  have hemb : IsOpenEmbedding τ.map :=
    .of_continuous_injective_isOpenMap continuous_const (fun _ _ _ => Subsingleton.elim _ _)
      fun V _ => show IsOpen ((fun _ => false) '' V : Set Bool) from isOpen_discrete _
  have hτ : τ ∈ Conical.pointsOrdered.charts := by
    refine Conical.pointsOrdered.str.mem_charts_of_local τ hLc
      (show L.str.1 < 2 from (Nat.cast_lt.2 Nat.one_lt_two : ((1 : ℕ) : ℕ∞) < (2 : ℕ)))
      ⟨hemb, ⟨⟨_, hemb.continuous⟩,
        ⟨fun _ => Conical.pointsOrdered.toStratifiedSpace.strat (false : Bool), continuous_const⟩,
        fun _ => rfl⟩, rfl, ?_⟩ fun z => ?_
    · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ -
      rw [Subsingleton.elim x y]
    exact ⟨β, hβ, univ, fun _ => (0, OpenCone.apex), fun _ => (0, OpenCone.apex), isOpen_univ,
      mem_univ _, Topology.smoothOn_subsingleton _ _ _ _, fun w _ => hβm _,
      Topology.smoothOn_subsingleton _ _ _ _, fun w _ => (hβm w).symm⟩
  have : ParacompactSpace ({(false : Bool)} : Set Conical.pointsOrdered.carrier) :=
    inferInstanceAs (ParacompactSpace ({false} : Set Bool))
  have hη := Conical.pointsOrdered.mem_charts_openSubspace
    (U := ({(false : Bool)} : Set Conical.pointsOrdered.carrier))
    (show IsOpen ({false} : Set Bool) from isOpen_discrete _)
    (φ := ⟨0, L.toStratifiedSpace, L.str, fun _ => ⟨(false : Bool), rfl⟩⟩) hτ
  have hlt := line.str.rank_lt_of_mem (h.2.1 _ hη)
  exact absurd (show (1 : ℕ∞) < 1 from hlt) (lt_irrefl 1)

/-- Following a cylinder embedding by the inclusion of an open subspace, or restricting one to
an open subspace that contains its image, gives a cylinder embedding. -/
theorem isOpenCylinderEmbedding_openSubspace_iff {X Y : ConicallySmoothStratifiedSpace}
    {U : Set Y.carrier} (hU : IsOpen U) [ParacompactSpace U] (φ : ℝ × X.carrier → U) :
    IsOpenCylinderEmbedding (X := X) (Y := Y.openSubspace hU) φ ↔
      IsOpenCylinderEmbedding (X := X) (Y := Y) fun z => (φ z).1 := by
  refine ⟨fun h => ⟨hU.isOpenEmbedding_subtypeVal.comp h.1, fun η hη => ?_, h.2.2⟩,
    fun h => ⟨IsOpenEmbedding.of_comp φ hU.isOpenEmbedding_subtypeVal h.1, fun η hη => ?_, h.2.2⟩⟩
  · exact Y.val_mem_charts hU (φ := lineChart (Y := Y.openSubspace hU) φ η) (h.2.1 η hη)
  · exact Y.mem_charts_openSubspace hU (φ := lineChart (Y := Y.openSubspace hU) φ η) (h.2.1 η hη)

/-! ### Collar-gluings -/

/-- The increasing diffeomorphism `t ↦ (2/π) arctan t` of the line with `(-1, 1)`. -/
def squash : ℝ ≃o Set.Ioo (-1 : ℝ) 1 :=
  StrictMono.orderIsoOfSurjective
    (fun t => ⟨2 / Real.pi * Real.arctan t, by
      have := Real.pi_pos
      have h₁ := Real.neg_pi_div_two_lt_arctan t
      have h₂ := Real.arctan_lt_pi_div_two t
      rw [Set.mem_Ioo, div_mul_eq_mul_div, lt_div_iff₀ this, div_lt_iff₀ this]
      constructor <;> nlinarith⟩)
    (fun a b h => Subtype.mk_lt_mk.2 (by
      have := Real.arctan_strictMono h
      have := Real.pi_pos
      gcongr)) <| by
      rintro ⟨y, hy₁, hy₂⟩
      refine ⟨Real.tan (Real.pi / 2 * y), Subtype.ext ?_⟩
      have := Real.pi_pos
      show 2 / Real.pi * Real.arctan _ = y
      rw [Real.arctan_tan (by nlinarith) (by nlinarith)]
      field_simp

theorem squash_eq : (fun t => (squash t : ℝ)) = fun t => 2 / Real.pi * Real.arctan t :=
  rfl

theorem contDiff_squash : ContDiff ℝ (⊤ : ℕ∞) fun t => (squash t : ℝ) := by
  rw [squash_eq]
  exact contDiff_const.mul Real.contDiff_arctan

theorem deriv_squash_pos (t : ℝ) : 0 < deriv (fun t => (squash t : ℝ)) t := by
  rw [squash_eq, ((Real.hasDerivAt_arctan t).const_mul (2 / Real.pi)).deriv]
  have := Real.pi_pos
  positivity

/-- The change of coordinate between two smooth increasing coordinates of the interval, the second
with positive derivative, is smooth. -/
theorem contDiff_change {ψ χ : ℝ ≃o Ioo (-1 : ℝ) 1}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) fun t => (ψ t : ℝ)) (hχ : ContDiff ℝ (⊤ : ℕ∞) fun t => (χ t : ℝ))
    (hd : ∀ t, 0 < deriv (fun t => (χ t : ℝ)) t) :
    ContDiff ℝ (⊤ : ℕ∞) fun t => χ.symm (ψ t) := by
  have he : IsOpenEmbedding fun t => (χ t : ℝ) :=
    isOpen_Ioo.isOpenEmbedding_subtypeVal.comp χ.toHomeomorph.isOpenEmbedding
  let P := he.toOpenPartialHomeomorph (fun t => (χ t : ℝ))
  have hP : ⇑P = fun t => (χ t : ℝ) := he.toOpenPartialHomeomorph_apply _
  have hval : ∀ t, P (χ.symm (ψ t)) = ψ t := fun t => by
    rw [hP]
    exact congrArg Subtype.val (χ.apply_symm_apply (ψ t))
  have hmem : ∀ t, (ψ t : ℝ) ∈ P.target := fun t =>
    hval t ▸ P.map_source (by simp [P])
  have hs : ∀ t, P.symm (ψ t) = χ.symm (ψ t) := fun t =>
    he.injective ((congrFun hP _).symm.trans ((P.right_inv (hmem t)).trans
      ((hval t).symm.trans (congrFun hP _))))
  refine contDiff_iff_contDiffAt.2 fun t => ?_
  have h := P.contDiffAt_symm_deriv (hd (P.symm (ψ t))).ne' (hmem t)
    (by rw [hP]; exact (hχ.differentiable (by simp) _).hasDerivAt) (by rw [hP]; exact hχ.contDiffAt)
  exact (h.comp t hψ.contDiffAt).congr_of_eventuallyEq (.of_forall fun u => (hs u).symm)

/-- A change of the coordinate of the line keeps cylinder embeddings. -/
theorem isOpenCylinderEmbedding_change {X Y : ConicallySmoothStratifiedSpace}
    {φ : ℝ × X.carrier → Y.carrier} (h : IsOpenCylinderEmbedding φ) (θ : ℝ ≃ₜ ℝ)
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθ' : ContDiff ℝ (⊤ : ℕ∞) θ.symm) :
    IsOpenCylinderEmbedding (X := X) (Y := Y) fun z => φ (θ z.1, z.2) := by
  refine ⟨h.1.comp (θ.prodCongr (.refl _)).isOpenEmbedding, fun η hη => ?_,
    fun z z' => h.2.2 (θ z.1, z.2) (θ z'.1, z'.2)⟩
  let e : EuclideanSpace ℝ (Fin (η.dim + 1)) ≃ₜ EuclideanSpace ℝ (Fin (η.dim + 1)) :=
    (splitFirst η.dim).trans ((θ.prodCongr (.refl _)).trans (splitFirst η.dim).symm)
  have hs : ∀ u : ℝ ≃ₜ ℝ, ContDiff ℝ (⊤ : ℕ∞) u → ContDiff ℝ (⊤ : ℕ∞)
      fun v => (splitFirst η.dim).symm (u (splitFirst η.dim v).1, (splitFirst η.dim v).2) :=
    fun u hu => (contDiff_splitFirst_symm η.dim).comp
      ((hu.comp (contDiff_splitFirst η.dim).fst).prodMk (contDiff_splitFirst η.dim).snd)
  have := diffeo_mem_charts Y.str (h.2.1 η hη) e (hs θ hθ) (hs θ.symm hθ')
  simpa [e, splitFirst] using! this

/-- A cylinder that fills the line is the line over one point, with a smooth coordinate. -/
theorem exists_diffeo_of_surjective {X : ConicallySmoothStratifiedSpace}
    {φ : ℝ × X.carrier → line.carrier} (h : IsOpenCylinderEmbedding φ)
    (hs : Function.Surjective φ) :
    ∃ g : ℝ ≃ₜ ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧ ContDiff ℝ (⊤ : ℕ∞) g.symm ∧
      ∀ t x, φ (t, x) = vec (g t) := by
  let G : X.carrier → ℝ → ℝ := fun x t => (show EuclideanSpace ℝ (Fin 1) from φ (t, x)) 0
  have hG : ∀ x t, φ (t, x) = vec (G x t) := fun x t => (vec_apply _).symm
  have hinj : ∀ {x y t s}, G x t = G y s → (t, x) = (s, y) := fun {x y t s} e =>
    h.1.injective ((hG x t).trans ((congrArg vec e).trans (hG y s).symm))
  have hcont : ∀ x, Continuous (G x) := fun x =>
    (PiLp.continuous_apply 2 _ 0).comp (h.1.continuous.comp (by fun_prop))
  -- the lines over the points are open and disjoint, so there is one
  have hopen : ∀ x, IsOpen (range (G x)) := fun x => isOpen_iff_mem_nhds.2 <| by
    rintro _ ⟨t, rfl⟩
    have key : ∀ a b, G x a < G x t → G x t < G x b → range (G x) ∈ 𝓝 (G x t) := fun a b ha hb =>
      Filter.mem_of_superset (Ioo_mem_nhds ha hb) fun c hc =>
        mem_range_of_exists_le_of_exists_ge (hcont x) ⟨a, hc.1.le⟩ ⟨b, hc.2.le⟩
    rcases (hcont x).strictMono_of_inj fun a b e => (Prod.mk.inj (hinj e)).1 with hm | hm
    · exact key (t - 1) (t + 1) (hm (by linarith)) (hm (by linarith))
    · exact key (t + 1) (t - 1) (hm (by linarith)) (hm (by linarith))
  obtain ⟨⟨t₀, x₀⟩, -⟩ := hs (vec 0)
  have huniv : range (G x₀) = univ := by
    refine IsClopen.eq_univ ⟨isOpen_compl_iff.1 ?_, hopen x₀⟩ ⟨_, t₀, rfl⟩
    have : (range (G x₀))ᶜ = ⋃ (x : X.carrier) (_ : x ≠ x₀), range (G x) := by
      ext c
      simp only [mem_compl_iff, mem_range, not_exists, mem_iUnion, exists_prop]
      refine ⟨fun hc => ?_, ?_⟩
      · obtain ⟨⟨t, x⟩, hz⟩ := hs (vec c)
        have hx : G x t = c := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) hz
        exact ⟨x, fun e => hc t (e ▸ hx), t, hx⟩
      · rintro ⟨x, hx, t, rfl⟩ s e
        exact hx (Prod.mk.inj (hinj e)).2.symm
    rw [this]
    exact isOpen_iUnion fun x => isOpen_iUnion fun _ => hopen x
  have hone : ∀ x, x = x₀ := fun x => by
    obtain ⟨s, hs⟩ := huniv.ge (mem_univ (G x 0))
    exact (Prod.mk.inj (hinj hs)).2.symm
  -- a chart at the point
  obtain ⟨η, hη, p, hp⟩ := X.str.exists_locus_chart x₀
  let τ := lineChart φ η
  have hτ : τ ∈ line.charts := h.2.1 η hη
  have : IsEmpty τ.link.carrier := Conical.isEmpty_link_euclidean hτ
  have hτe := line.str.isOpenEmbedding_map hτ
  have hι := Conical.identityChart_mem_euclidean 1
  let c : ℝ → EuclideanSpace ℝ (Fin (η.dim + 1)) := fun t =>
    WithLp.toLp 2 (Fin.cons t fun i => p i)
  have hc : ContDiff ℝ (⊤ : ℕ∞) c := by
    refine contDiff_euclidean.2 fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [c] using! contDiff_id
    · simpa [c] using! contDiff_const
  have hval : ∀ t, τ.map (c t, OpenCone.apex) = vec (G x₀ t) := fun t =>
    (lineChart_map_cons φ η t p _).trans ((congrArg (fun x => φ (t, x)) hp).trans (hG x₀ t))
  have hsm : ContDiff ℝ (⊤ : ℕ∞) (G x₀) := by
    have h1 := contDiffOn_univ.1 (contDiffOn_of_smoothOn isOpen_univ
      (smoothOn_transition line.str hτ hι (fun z => (τ.map z, OpenCone.apex)) univ fun z _ => rfl))
    have e : G x₀ = fun t => (show EuclideanSpace ℝ (Fin 1) from τ.map (c t, OpenCone.apex)) 0 :=
      funext fun t => (congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) (hval t)).symm
    rw [e]
    exact (contDiff_piLp_apply (i := (0 : Fin 1)) 2).comp (h1.comp hc)
  have : Nonempty (EuclideanSpace ℝ (Fin τ.dim) × OpenCone τ.link.carrier) := ⟨(0, OpenCone.apex)⟩
  let k := fun w : EuclideanSpace ℝ (Fin 1) × OpenCone StratifiedSpace.empty.carrier =>
    Function.invFun τ.map w.1
  let g : ℝ ≃ ℝ := Equiv.ofBijective (G x₀)
    ⟨fun a b e => (Prod.mk.inj (hinj e)).1, fun b => huniv.ge (mem_univ b)⟩
  have hr : ∀ s, τ.map (c (g.symm s), OpenCone.apex) = vec s := fun s =>
    (hval _).trans (congrArg vec (g.apply_symm_apply s))
  have hsm' : ContDiff ℝ (⊤ : ℕ∞) g.symm := by
    have h1 := contDiffOn_univ.1 (contDiffOn_of_smoothOn isOpen_univ
      (smoothOn_transition line.str hι hτ k univ fun w _ =>
        Function.invFun_eq ⟨_, (hr (w.1 0)).trans (vec_apply w.1)⟩))
    have hvec : ContDiff ℝ (⊤ : ℕ∞) vec := contDiff_euclidean.2 fun _ => contDiff_id
    have e : ⇑g.symm = fun s => (k (vec s, OpenCone.apex)).1 0 := funext fun s => by
      have : k (vec s, OpenCone.apex) = (c (g.symm s), OpenCone.apex) := by
        show Function.invFun τ.map (vec s) = _
        rw [← hr s]
        exact Function.leftInverse_invFun hτe.injective _
      rw [this]
      simp [c]
    rw [e]
    exact (contDiff_piLp_apply (i := (0 : Fin (η.dim + 1))) 2).comp (h1.comp hvec)
  exact ⟨⟨g, hsm.continuous, hsm'.continuous⟩, hsm, hsm', fun t x => by
    rw [hone x]
    exact hG x₀ t⟩

/-- A smooth change of the line onto an open part of it keeps cylinder embeddings. -/
theorem isOpenCylinderEmbedding_shrink {X Y : ConicallySmoothStratifiedSpace}
    {φ : ℝ × X.carrier → Y.carrier} (h : IsOpenCylinderEmbedding φ) {θ k : ℝ → ℝ}
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (ho : IsOpenEmbedding θ) (hk : ContDiffOn ℝ (⊤ : ℕ∞) k (range θ))
    (hkθ : ∀ t, k (θ t) = t) :
    IsOpenCylinderEmbedding (X := X) (Y := Y) fun z => φ (θ z.1, z.2) := by
  refine ⟨h.1.comp (ho.prodMap .id), fun η hη => ?_,
    fun z z' => h.2.2 (θ z.1, z.2) (θ z'.1, z'.2)⟩
  have hη' := h.2.1 η hη
  have hL : CompactSpace η.link.carrier := X.str.compactSpace_link hη
  let s := splitFirst η.dim
  let e : EuclideanSpace ℝ (Fin (η.dim + 1)) → EuclideanSpace ℝ (Fin (η.dim + 1)) :=
    fun v => s.symm (θ (s v).1, (s v).2)
  let e' : EuclideanSpace ℝ (Fin (η.dim + 1)) → EuclideanSpace ℝ (Fin (η.dim + 1)) :=
    fun v => s.symm (k (s v).1, (s v).2)
  have he : ContDiff ℝ (⊤ : ℕ∞) e := (contDiff_splitFirst_symm η.dim).comp
    ((hθ.comp (contDiff_splitFirst η.dim).fst).prodMk (contDiff_splitFirst η.dim).snd)
  have hV : IsOpen {v | (s v).1 ∈ range θ} :=
    ho.isOpen_range.preimage (continuous_fst.comp s.continuous)
  have he' : ContDiffOn ℝ (⊤ : ℕ∞) e' {v | (s v).1 ∈ range θ} :=
    (contDiff_splitFirst_symm η.dim).comp_contDiffOn
      ((hk.comp (contDiff_splitFirst η.dim).fst.contDiffOn fun v hv => hv).prodMk
        (contDiff_splitFirst η.dim).snd.contDiffOn)
  have hse : ∀ v, s (e v) = (θ (s v).1, (s v).2) := fun v => s.apply_symm_apply _
  have hee : ∀ v, e' (e v) = v := fun v => by
    show s.symm (k (s (e v)).1, (s (e v)).2) = v
    rw [hse, hkθ]
    exact s.symm_apply_apply v
  have hoe : IsOpenEmbedding e :=
    s.symm.isOpenEmbedding.comp ((ho.prodMap .id).comp s.isOpenEmbedding)
  have hσ : IsOpenEmbedding fun z : EuclideanSpace ℝ (Fin (η.dim + 1)) × OpenCone η.link.carrier =>
      (e z.1, z.2) := hoe.prodMap .id
  have := Y.str.comp_mem_charts hη' (η.dim + 1) η.str hL (Y.str.rank_lt_of_mem hη')
    (fun z => (e z.1, z.2))
    ((Y.str.isStratifiedOpenEmbedding_map hη').comp ⟨hσ, ⟨⟨_, hσ.continuous⟩,
      ContinuousMap.id _, fun _ => rfl⟩, rfl, fun _ _ _ _ h => h⟩)
    ⟨hσ, Conical.smoothOn_base η.str isOpen_univ he.contDiffOn (mapsTo_univ _ _), fun g hg =>
      (Conical.smoothOn_base η.str hV he' (by
        rintro _ ⟨z, rfl⟩
        exact ⟨_, (congrArg Prod.fst (hse z.1)).symm⟩)).congr fun y hy => by
          obtain ⟨z, rfl⟩ := hy
          exact (hg z).trans (Prod.ext (hee z.1).symm rfl)⟩
  refine cast (congrArg (fun m => (⟨η.dim + 1, η.link, η.str, m⟩ :
    BasicChart ConicallySmoothStructure Y.toStratifiedSpace) ∈ Y.charts) (funext fun z => ?_)) this
  show φ ((e z.1) 0, η.map (WithLp.toLp 2 fun i => (e z.1) i.succ, z.2)) = φ (θ (z.1 0), _)
  simp [e, s, splitFirst]

/-- A continuous function of a singular manifold, on the family whose only member it is. -/
def onOne {X : ConicallySmoothStratifiedSpace} (g : C(X.carrier, ℝ)) :
    C(Σ _ : Fin 1, X.carrier, ℝ) :=
  ⟨fun p => g p.2, continuous_sigma fun _ => g.continuous⟩

/-- A collar-gluing of a singular manifold `X`: a continuous function with values in `[-1, 1]` and a
cylinder that fills the part over the open interval, over one fixed coordinate of it. -/
theorem isTrivialOverInterval_iff {X : ConicallySmoothStratifiedSpace} (g : C(X.carrier, ℝ)) :
    IsTrivialOverInterval (fun _ : Fin 1 => X) (onOne g) ↔
      (∀ x, g x ∈ Icc (-1 : ℝ) 1) ∧
        ∃ (X₀ : ConicallySmoothStratifiedSpace) (φ : ℝ × X₀.carrier → X.carrier),
          IsOpenCylinderEmbedding φ ∧ range φ = g ⁻¹' Ioo (-1 : ℝ) 1 ∧
            ∀ t x, g (φ (t, x)) = squash t := by
  constructor
  · rintro ⟨hg, j, X₀, φ, ψ, hφ, hψ, hd, hr, hf⟩
    let θ : ℝ ≃ₜ ℝ := (squash.trans ψ.symm).toHomeomorph
    refine ⟨fun x => hg ⟨0, x⟩, X₀, fun z => φ (θ z.1, z.2), isOpenCylinderEmbedding_change hφ θ
      (contDiff_change contDiff_squash hψ hd) (contDiff_change hψ contDiff_squash deriv_squash_pos),
      ?_, fun t x => ?_⟩
    · refine ((θ.surjective.prodMap Function.surjective_id).range_comp φ).trans (Set.ext fun x => ?_)
      refine Iff.trans ?_ (Set.ext_iff.1 hr ⟨j, x⟩)
      exact ⟨fun ⟨z, hz⟩ => ⟨z, congrArg (Sigma.mk j) hz⟩,
        fun ⟨z, hz⟩ => ⟨z, sigma_mk_injective (β := fun _ : Fin 1 => X.carrier) hz⟩⟩
    · exact (hf _ x).trans (congrArg Subtype.val (ψ.apply_symm_apply (squash t)))
  · rintro ⟨hg, X₀, φ, hφ, hr, hf⟩
    refine ⟨fun p => hg p.2, 0, X₀, φ, squash, hφ, contDiff_squash, deriv_squash_pos, ?_, hf⟩
    ext ⟨i, x⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    refine Iff.trans ?_ (Set.ext_iff.1 hr x)
    exact ⟨fun ⟨z, hz⟩ => ⟨z, sigma_mk_injective (β := fun _ : Fin 1 => X.carrier) hz⟩,
      fun ⟨z, hz⟩ => ⟨z, congrArg (Sigma.mk 0) hz⟩⟩

/-- How the one-member family that gives the manifold is indexed does not matter. -/
theorem isTrivialOverInterval_iff_onOne {ι : Type} [Unique ι]
    (X : ι → ConicallySmoothStratifiedSpace) (f : C(Σ i, (X i).carrier, ℝ)) :
    IsTrivialOverInterval X f ↔ IsTrivialOverInterval (fun _ : Fin 1 => X default)
      (onOne (f.comp (ContinuousMap.sigmaMk (X := fun i => (X i).carrier) default))) := by
  have key : ∀ p : Σ i, (X i).carrier, ∃ x : (X default).carrier, p = ⟨default, x⟩ := by
    rintro ⟨i, x⟩
    obtain rfl := Unique.eq_default i
    exact ⟨x, rfl⟩
  constructor
  · rintro ⟨hg, j, X₀, φ, ψ, hφ, hψ, hd, hr, hf⟩
    obtain rfl := Unique.eq_default j
    refine ⟨fun p => hg _, 0, X₀, φ, ψ, hφ, hψ, hd, Set.ext fun p => ?_, hf⟩
    obtain ⟨i, x⟩ := p
    obtain rfl : i = 0 := Subsingleton.elim _ _
    refine Iff.trans ?_ (Set.ext_iff.1 hr ⟨default, x⟩)
    exact ⟨fun ⟨z, hz⟩ => ⟨z, congrArg (fun q : Σ _ : Fin 1, (X default).carrier =>
        (⟨default, q.2⟩ : Σ i, (X i).carrier)) hz⟩,
      fun ⟨z, hz⟩ => ⟨z, congrArg (Sigma.mk 0)
        (sigma_mk_injective (β := fun i => (X i).carrier) hz)⟩⟩
  · rintro ⟨hg, j, X₀, φ, ψ, hφ, hψ, hd, hr, hf⟩
    refine ⟨fun p => ?_, default, X₀, φ, ψ, hφ, hψ, hd, Set.ext fun p => ?_, hf⟩
    · obtain ⟨x, rfl⟩ := key p
      exact hg ⟨0, x⟩
    · obtain ⟨x, rfl⟩ := key p
      refine Iff.trans ?_ (Set.ext_iff.1 hr ⟨j, x⟩)
      exact ⟨fun ⟨z, hz⟩ => ⟨z, congrArg (Sigma.mk j)
          (sigma_mk_injective (β := fun i => (X i).carrier) hz)⟩,
        fun ⟨z, hz⟩ => ⟨z, congrArg (fun q : Σ _ : Fin 1, (X default).carrier =>
          (⟨default, q.2⟩ : Σ i, (X i).carrier)) hz⟩⟩

/-- A function is a collar-gluing exactly when it has values in `[-1, 1]` and the part of the manifold
over the open interval is isomorphic to a product with the line, over the interval; values of posets
that no point takes do not matter. -/
theorem isTrivialOverInterval_iff_isomorphism {X : ConicallySmoothStratifiedSpace}
    (g : C(X.carrier, ℝ)) :
    IsTrivialOverInterval (fun _ : Fin 1 => X) (onOne g) ↔
      (∀ x, g x ∈ Icc (-1 : ℝ) 1) ∧
        ∃ (X₀ : ConicallySmoothStratifiedSpace) (φ : ℝ × X₀.carrier → X.carrier),
          IsIsomorphismOntoImage φ ∧ range φ = g ⁻¹' Ioo (-1 : ℝ) 1 ∧
            ∀ t x, g (φ (t, x)) = squash t := by
  rw [isTrivialOverInterval_iff]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨X₀, φ, hφ, h⟩
    exact ⟨X₀, φ, isIsomorphismOntoImage_of_cylinder hφ, h⟩
  · rintro ⟨X₀, φ, hφ, hr, hf⟩
    obtain ⟨H, e, he, -⟩ := exists_cylinder_of_isomorphism hφ
    exact ⟨H, fun z => φ (z.1, e.symm z.2), he,
      ((Function.surjective_id.prodMap e.symm.surjective).range_comp φ).trans hr, fun t x => hf t _⟩

/-- The orientation of the interval does not matter: the two pieces may change places. -/
theorem isTrivialOverInterval_neg {X : ConicallySmoothStratifiedSpace} {g : C(X.carrier, ℝ)}
    (h : IsTrivialOverInterval (fun _ : Fin 1 => X) (onOne g)) :
    IsTrivialOverInterval (fun _ : Fin 1 => X) (onOne (-g)) := by
  rw [isTrivialOverInterval_iff] at h ⊢
  obtain ⟨hg, X₀, φ, hφ, hr, hf⟩ := h
  refine ⟨fun x => ⟨neg_le_neg (hg x).2, neg_le.1 (hg x).1⟩, X₀, fun z => φ (-z.1, z.2),
    isOpenCylinderEmbedding_change hφ (Homeomorph.neg ℝ) contDiff_neg contDiff_neg, ?_,
    fun t x => ?_⟩
  · refine (((Homeomorph.neg ℝ).surjective.prodMap Function.surjective_id).range_comp φ).trans
      (hr.trans (Set.ext fun x => ?_))
    simp only [mem_preimage, mem_Ioo, ContinuousMap.neg_apply]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  · have h2 : (squash (-t) : ℝ) = -squash t := by
      show 2 / Real.pi * Real.arctan (-t) = -(2 / Real.pi * Real.arctan t)
      rw [Real.arctan_neg, mul_neg]
    rw [ContinuousMap.neg_apply, hf, h2, neg_neg]

/-- The fibre is the level set at zero: the part of the manifold over the interval is its product
with the interval. -/
theorem exists_homeomorph_of_isTrivialOverInterval {X : ConicallySmoothStratifiedSpace}
    {g : C(X.carrier, ℝ)} (h : IsTrivialOverInterval (fun _ : Fin 1 => X) (onOne g)) :
    ∃ e : g ⁻¹' Ioo (-1 : ℝ) 1 ≃ₜ Ioo (-1 : ℝ) 1 × g ⁻¹' {0}, ∀ p, ((e p).1 : ℝ) = g p.1 := by
  obtain ⟨-, X₀, φ, hφ, hr, hf⟩ := (isTrivialOverInterval_iff g).1 h
  let a : ℝ × X₀.carrier ≃ₜ g ⁻¹' Ioo (-1 : ℝ) 1 :=
    hφ.1.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)
  have h₀ : squash 0 = ⟨0, by norm_num⟩ := Subtype.ext (by
    show 2 / Real.pi * Real.arctan 0 = 0
    simp)
  have h0 : range (fun x => φ (0, x)) = g ⁻¹' {0} := by
    ext p
    constructor
    · rintro ⟨x, rfl⟩
      exact (hf _ x).trans (congrArg Subtype.val h₀)
    · intro hp
      obtain ⟨⟨t, x⟩, rfl⟩ := hr.ge (show p ∈ g ⁻¹' Ioo (-1 : ℝ) 1 from by
        rw [mem_preimage, (hp : g p = 0)]
        norm_num)
      refine ⟨x, congrArg (fun s => φ (s, x)) ?_⟩
      exact squash.injective (h₀.trans (Subtype.ext ((hp : g _ = 0).symm.trans (hf t x))))
  let b : X₀.carrier ≃ₜ g ⁻¹' {0} :=
    (hφ.1.isEmbedding.comp (isEmbedding_prodMkRight 0)).toHomeomorph.trans (Homeomorph.setCongr h0)
  refine ⟨a.symm.trans (squash.toHomeomorph.prodCongr b), fun p => ?_⟩
  obtain ⟨⟨t, x⟩, rfl⟩ := a.surjective p
  show (squash (a.symm (a (t, x))).1 : ℝ) = _
  rw [a.symm_apply_apply]
  exact (hf t x).symm

/-- The values of a collar-gluing: if the collar is not empty all of the open interval. -/
theorem Ioo_subset_range {X : ConicallySmoothStratifiedSpace} {g : C(X.carrier, ℝ)}
    (h : IsTrivialOverInterval (fun _ : Fin 1 => X) (onOne g)) {x : X.carrier}
    (hx : g x ∈ Ioo (-1 : ℝ) 1) : Ioo (-1 : ℝ) 1 ⊆ range g := by
  obtain ⟨-, X₀, φ, hφ, hr, hf⟩ := (isTrivialOverInterval_iff g).1 h
  obtain ⟨⟨-, x₀⟩, -⟩ := hr.ge hx
  exact fun s hs => ⟨φ (squash.symm ⟨s, hs⟩, x₀),
    (hf _ _).trans (congrArg Subtype.val (squash.apply_symm_apply _))⟩

/-- A continuous function with values `-1` and `1` only is a collar-gluing, with empty collar: so a
disjoint union is cut by the function that is `-1` on one part and `1` on the other. -/
theorem isTrivialOverInterval_of_empty {X : ConicallySmoothStratifiedSpace} {g : C(X.carrier, ℝ)}
    (hg : ∀ x, g x = -1 ∨ g x = 1) : IsTrivialOverInterval (fun _ : Fin 1 => X) (onOne g) := by
  refine (isTrivialOverInterval_iff g).2 ⟨fun x => by rcases hg x with h | h <;> rw [h] <;> norm_num,
    Conical.emptySpace, fun z => PEmpty.elim z.2, isOpenCylinderEmbedding_empty _,
    Set.ext fun x => ⟨?_, fun h => ?_⟩, fun t x => PEmpty.elim x⟩
  · rintro ⟨z, rfl⟩
    exact PEmpty.elim z.2
  · rcases hg x with h' | h' <;> rw [mem_preimage, h'] at h <;> norm_num at h

/-- The constant zero is a collar-gluing of no nonempty manifold: its values would fill the
interval. -/
theorem isTrivialOverInterval_zero_iff (X : ConicallySmoothStratifiedSpace) :
    IsTrivialOverInterval (fun _ : Fin 1 => X) (onOne 0) ↔ IsEmpty X.carrier := by
  constructor
  · refine fun h => ⟨fun x => ?_⟩
    obtain ⟨y, hy⟩ := Ioo_subset_range h (x := x) (by norm_num)
      (show (1 / 2 : ℝ) ∈ Ioo (-1 : ℝ) 1 by norm_num)
    norm_num at hy
  · exact fun h => isTrivialOverInterval_of_empty fun x => (h.false x).elim

/-- A function with a value outside `[-1, 1]` is no collar-gluing. -/
theorem not_isTrivialOverInterval_two {X : ConicallySmoothStratifiedSpace} (x : X.carrier) :
    ¬ IsTrivialOverInterval (fun _ : Fin 1 => X) (onOne (ContinuousMap.const _ 2)) := fun h => by
  have := (h.1 ⟨0, x⟩).2
  norm_num [onOne] at this


/-- The function of the line with values in the interval that a function of the coordinate gives. -/
def lineFun (u : C(ℝ, ℝ)) : C(line.carrier, ℝ) :=
  ⟨fun v => squash (u ((show EuclideanSpace ℝ (Fin 1) from v) 0)),
    contDiff_squash.continuous.comp (u.continuous.comp (PiLp.continuous_apply 2 _ 0))⟩

/-- A function of the line with values in the open interval is a collar-gluing exactly when it is a
diffeomorphism with the interval, of either orientation. -/
theorem isTrivialOverInterval_lineFun_iff (u : C(ℝ, ℝ)) :
    IsTrivialOverInterval (fun _ : Fin 1 => line) (onOne (lineFun u)) ↔
      Function.Bijective u ∧ ContDiff ℝ (⊤ : ℕ∞) u ∧ ∀ t, deriv u t ≠ 0 := by
  rw [isTrivialOverInterval_iff]
  constructor
  · rintro ⟨-, X₀, φ, hφ, hr, hf⟩
    have hs : Function.Surjective φ := fun v => hr.ge (squash _).2
    obtain ⟨g, hg, hg', hv⟩ := exists_diffeo_of_surjective hφ hs
    obtain ⟨⟨-, x⟩, -⟩ := hs (vec 0)
    have hu : ∀ t, u (g t) = t := fun t => squash.injective (Subtype.ext ((hf t x).symm.trans (by
      rw [hv]
      rfl)).symm)
    have e : ⇑u = g.symm := funext fun s => by
      have := hu (g.symm s)
      rwa [g.apply_symm_apply] at this
    rw [e]
    refine ⟨g.symm.bijective, hg', fun s hs' => ?_⟩
    have h1 : HasDerivAt (fun t => g.symm (g t)) (deriv g.symm s * deriv g (g.symm s)) (g.symm s) := by
      refine HasDerivAt.comp (g.symm s) ?_ (hg.differentiable (by simp) _).hasDerivAt
      rw [g.apply_symm_apply]
      exact (hg'.differentiable (by simp) _).hasDerivAt
    rw [hs', zero_mul, show (fun t => g.symm (g t)) = id from funext g.symm_apply_apply] at h1
    simpa using h1.unique (hasDerivAt_id _)
  · rintro ⟨hb, hc, hd⟩
    have ho : IsOpenMap u := isOpenMap_of_hasStrictDerivAt
      (fun t => hc.contDiffAt.hasStrictDerivAt (by simp)) hd
    let e : ℝ ≃ₜ ℝ := (Equiv.ofBijective u hb).toHomeomorphOfContinuousOpen hc.continuous ho
    have he' : ContDiff ℝ (⊤ : ℕ∞) e.symm := contDiff_iff_contDiffAt.2 fun s =>
      e.toOpenPartialHomeomorph.contDiffAt_symm_deriv (hd (e.symm s)) (mem_univ s)
        (hc.differentiable (by simp) _).hasDerivAt hc.contDiffAt
    refine ⟨fun v => Ioo_subset_Icc_self (squash _).2, point, fun z => vec (e.symm z.1),
      isOpenCylinderEmbedding_change isOpenCylinderEmbedding_line e.symm he' hc,
      Set.ext fun v => ⟨fun _ => (squash _).2, fun _ => ?_⟩, fun t x =>
        congrArg (fun a => (squash a : ℝ)) (e.apply_symm_apply t)⟩
    refine ⟨(e ((show EuclideanSpace ℝ (Fin 1) from v) 0), (0 : EuclideanSpace ℝ (Fin 0))), ?_⟩
    show vec (e.symm (e _)) = v
    rw [e.symm_apply_apply]
    exact vec_apply _

/-- The coordinate of the line is a collar-gluing, the fibre being a point. -/
theorem isTrivialOverInterval_line :
    IsTrivialOverInterval (fun _ : Fin 1 => line) (onOne (lineFun (ContinuousMap.id ℝ))) :=
  (isTrivialOverInterval_lineFun_iff _).2
    ⟨Function.bijective_id, contDiff_id, fun t => by simp⟩

/-- The inverse of the standard map of the line to the interval is smooth. -/
theorem contDiffOn_tan : ContDiffOn ℝ (⊤ : ℕ∞) (fun s => Real.tan (Real.pi / 2 * s))
    (range fun t => (squash t : ℝ)) := by
  rintro _ ⟨t, rfl⟩
  refine (ContDiffAt.comp _ (Real.contDiffAt_tan.2 ?_)
    (contDiff_const.mul contDiff_id).contDiffAt).contDiffWithinAt
  have : Real.pi / 2 * (squash t : ℝ) = Real.arctan t := by
    show Real.pi / 2 * (2 / Real.pi * Real.arctan t) = _
    field_simp
  simp only [id, this]
  exact (Real.cos_arctan_pos t).ne'

/-- The coordinate of the line cut off at `-1` and `1` glues the product of any singular manifold `X₀`
with the line from the products with two half-lines, along the product with the interval.  It is no
smooth function at the ends. -/
theorem isTrivialOverInterval_clamp (X₀ : ConicallySmoothStratifiedSpace)
    [ParacompactSpace (ℝ × X₀.carrier)] :
    IsTrivialOverInterval (fun _ : Fin 1 => lineProduct X₀)
      (onOne ⟨fun z : ℝ × X₀.carrier => max (-1) (min z.1 1), by fun_prop⟩) := by
  refine (isTrivialOverInterval_iff _).2 ⟨fun z => ?_, X₀, fun z => ((squash z.1 : ℝ), z.2),
    isOpenCylinderEmbedding_shrink (φ := id) (X := X₀) (Y := lineProduct X₀)
      ⟨IsOpenEmbedding.id, fun _ hη => mem_charts_lineProduct hη, fun _ _ => Iff.rfl⟩
      contDiff_squash (isOpen_Ioo.isOpenEmbedding_subtypeVal.comp squash.toHomeomorph.isOpenEmbedding)
      contDiffOn_tan fun t => ?_, Set.ext fun z => ?_, fun t x => ?_⟩
  · exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
  · show Real.tan (Real.pi / 2 * (2 / Real.pi * Real.arctan t)) = t
    rw [← mul_assoc, show Real.pi / 2 * (2 / Real.pi) = 1 by field_simp, one_mul, Real.tan_arctan]
  · have hz : max (-1) (min z.1 1) ∈ Ioo (-1 : ℝ) 1 ↔ z.1 ∈ Ioo (-1 : ℝ) 1 := by
      simp [mem_Ioo]
    refine Iff.trans ⟨?_, fun h => ⟨(squash.symm ⟨z.1, h⟩, z.2), ?_⟩⟩ hz.symm
    · rintro ⟨w, rfl⟩
      exact (squash w.1).2
    · exact Prod.ext (congrArg Subtype.val (squash.apply_symm_apply _)) rfl
  · show max (-1) (min (squash t : ℝ) 1) = squash t
    rw [min_eq_left (squash t).2.2.le, max_eq_right (squash t).2.1.le]


/-- The coordinate of two ordered lines is a collar-gluing with singular fibre, two ordered
points. -/
theorem isTrivialOverInterval_ordered :
    IsTrivialOverInterval (fun _ : Fin 1 => Conical.linesOrdered) (onOne
      ⟨fun p => squash ((show EuclideanSpace ℝ (Fin 1) from
        (show Σ _ : Bool, line.carrier from p).2) 0), continuous_sigma fun _ =>
          contDiff_squash.continuous.comp (PiLp.continuous_apply 2 _ 0)⟩) := by
  refine (isTrivialOverInterval_iff _).2 ⟨fun p => Ioo_subset_Icc_self (squash _).2,
    Conical.pointsOrdered, ordered, isOpenCylinderEmbedding_ordered,
    Set.ext fun p => ⟨fun _ => (squash _).2, fun _ => ?_⟩, fun t x => rfl⟩
  obtain ⟨σ, v⟩ := p
  exact ⟨((show EuclideanSpace ℝ (Fin 1) from v) 0, σ),
    congrArg (fun w => (⟨σ, w⟩ : Conical.linesOrdered.carrier)) (vec_apply v)⟩

/-- The cubed coordinate is none, as it is no submersion at the origin. -/
theorem not_isTrivialOverInterval_cube :
    ¬ IsTrivialOverInterval (fun _ : Fin 1 => line)
      (onOne (lineFun ⟨fun t => t ^ 3, continuous_pow 3⟩)) := fun h =>
  ((isTrivialOverInterval_lineFun_iff _).1 h).2.2 0 (by simp)

/-- The function `t + t |t|` has positive derivative but is none, as it has no second derivative
at the origin. -/
theorem not_isTrivialOverInterval_bend :
    ¬ IsTrivialOverInterval (fun _ : Fin 1 => line)
      (onOne (lineFun ⟨fun t => t + t * |t|, by fun_prop⟩)) := by
  intro h
  have hc : ContDiff ℝ (⊤ : ℕ∞) fun t : ℝ => t + t * |t| :=
    ((isTrivialOverInterval_lineFun_iff _).1 h).2.1
  have hD : ∀ t : ℝ, t ≠ 0 → deriv (fun t : ℝ => t + t * |t|) t = 1 + 2 * |t| := fun t ht => by
    have h1 : HasDerivAt (fun t : ℝ => t + t * |t|) (1 + (1 * |t| + t * SignType.sign t)) t :=
      (hasDerivAt_id t).fun_add ((hasDerivAt_id t).fun_mul (hasDerivAt_abs ht))
    rw [h1.deriv, one_mul, self_mul_sign, two_mul]
  have hd : DifferentiableAt ℝ (deriv fun t : ℝ => t + t * |t|) 0 :=
    (contDiff_infty_iff_deriv.1 hc).2.differentiable (by simp) 0
  have h0 : deriv (fun t : ℝ => t + t * |t|) 0 = 1 + 2 * |0| :=
    tendsto_nhds_unique (l := 𝓝[≠] (0 : ℝ)) (hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (((by fun_prop : Continuous fun t : ℝ => 1 + 2 * |t|).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds).congr' (by
          filter_upwards [self_mem_nhdsWithin] with t ht using (hD t ht).symm))
  have e : (fun t : ℝ => |t|) = fun t => (deriv (fun t : ℝ => t + t * |t|) t - 1) / 2 :=
    funext fun t => by
      rcases eq_or_ne t 0 with rfl | ht
      · rw [h0]; ring
      · rw [hD t ht]; ring
  exact not_differentiableAt_abs_zero
    ((hd.sub_const 1).div_const 2 |>.congr_of_eventuallyEq (.of_eq e))

end CylinderSanity

end
