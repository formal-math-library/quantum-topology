import Canon.Tangle.Higher.TangInSimplex
import Canon.Lemmas.Tangle.Higher.TangInPoints
import Canon.Lemmas.Tangle.Higher.TangInEuclidean
import Canon.Lemmas.Tangle.Higher.TiltedLine
import Canon.Lemmas.Tangle.Higher.SphereFraming
import Canon.Lemmas.Tangle.Higher.FramedCup
import Canon.Lemmas.Bordism.Higher.Calculus

/-!
# Tests for the simplices of framed tangles in a framed manifold

For every framed manifold the straight segments over finitely many points form a tangle, on the
circle for instance; the open subsets of `V × ℝ^k` do not.  Members have dimension `k`, slices are
compact, and tangles of dimension zero are the finite subsets.  For `ℝ^r` framed by itself the
simplices are those of the tangles in `ℝ^r`, so that a framing starts at the normal planes and may
turn, as on a tilted line.
-/

namespace HigherTangle

namespace TangInSimplex

namespace Sanity

open scoped Manifold ContDiff

open HigherBord Module

universe u

variable {r : ℕ} {V : Type u} [TopologicalSpace V] [ChartedSpace (EuclideanSpace ℝ (Fin r)) V]
  [IsManifold (𝓡 r) ∞ V]
  {τ : StableFraming (𝓡 r) V (Fin 0 → ℝ) (EuclideanSpace ℝ (Fin r))} {k l : ℕ}
  {q : Fin (0 + k) → ℕ}

/-! ### Examples -/

/-- For every framed manifold, every finite set `S` of its points and all intervals `I`, the
straight segments over `S` in the boxes are the manifold of a tangle with these intervals. -/
theorem exists_straight (τ : StableFraming (𝓡 r) V (Fin 0 → ℝ) (EuclideanSpace ℝ (Fin r)))
    (S : Set V) (hS : S.Finite) (I : ∀ i : Fin (0 + k), IntSimplex (q i) l) :
    ∃ σ : TangInSimplex τ k q l, σ.I = I ∧ σ.M = {x | x.1 ∈ S ∧ x.2 ∈ boxFamily I} :=
  ⟨TangInSimplex.straight τ S hS I, rfl, rfl⟩

/-- A framed manifold with a point has non-empty tangles with any number of intervals. -/
theorem exists_nonempty (τ : StableFraming (𝓡 r) V (Fin 0 → ℝ) (EuclideanSpace ℝ (Fin r)))
    (v : V) (k l : ℕ) (q : Fin (0 + k) → ℕ) : ∃ σ : TangInSimplex τ k q l, σ.M.Nonempty := by
  refine ⟨TangInSimplex.straight τ {v} (Set.finite_singleton v)
    fun i => IntSimplex.const (q i) l (-1) 1 (by norm_num),
    ⟨(v, 0, ExtSimplex.vertex 0), rfl, fun i => ?_⟩⟩
  simp

/-- The framing of the circle by the determinant against the position, with values in the
Euclidean line. -/
noncomputable def circleFraming :
    StableFraming (𝓡 1) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (Fin 0 → ℝ)
      (EuclideanSpace ℝ (Fin 1)) :=
  StableFraming.circle.mapEquiv
    ((EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)).symm

/-- On the framed circle, not a vector space, there are non-empty tangles of every dimension. -/
theorem exists_nonempty_circle (k : ℕ) :
    ∃ σ : TangInSimplex circleFraming k (fun _ => 1) 0, σ.M.Nonempty :=
  exists_nonempty circleFraming
    ⟨EuclideanSpace.single 0 1, by simp⟩ k 0 _

/-! ### Properties -/

/-- The slice of a tangle at a point of the box is compact: the objects are compact. -/
theorem isCompact_slice (σ : TangInSimplex τ k q l) (t : Fin (0 + k) → ℝ) (s : ExtSimplex l)
    (h : (t, s) ∈ boxFamily σ.I) : IsCompact {v : V | (v, t, s) ∈ σ.M} :=
  σ.isCompact_slice t s h

/-- The members are `k`-dimensional: they have codimension `r` in `V × ℝ^k`. -/
theorem finrank_tangentSpaceAt_member (σ : TangInSimplex τ k q l) (s : ExtSimplex l)
    (x : member σ.M s) :
    finrank ℝ (tangentSpaceAt ((𝓡 r).prod (𝓡 (0 + k))) (member σ.M s) x.1 :
      Submodule ℝ (EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin (0 + k)))) = k :=
  σ.finrank_tangentSpaceAt_member s x

/-- At time `1` the plane of a framing is the plane of the first `r` coordinates. -/
theorem mem_framing_one_iff (σ : TangInSimplex τ k q l) (s : ExtSimplex l) (x : member σ.M s)
    (u : EuclideanSpace ℝ (Fin r ⊕ Fin (0 + k))) :
    u ∈ ((σ.framing s).toFun x 1).toSubmodule ↔ ∀ j : Fin k, u (Sum.inr (Fin.natAdd 0 j)) = 0 := by
  rw [(σ.framing s).map_one x]
  rfl

/-- Along a path of parameters the planes of the framings at a point of all the members over the
path do not jump. -/
theorem continuous_framing_path (σ : TangInSimplex τ k q l)
    (v : V × EuclideanSpace ℝ (Fin (0 + k))) (c : ℝ → ExtSimplex l) (hc : Continuous c)
    (hv : ∀ a, v ∈ member σ.M (c a)) (t : unitInterval) :
    Continuous fun a => (σ.framing (c a)).toFun ⟨v, hv a⟩ t :=
  σ.continuous_framing.comp
    ((Continuous.subtype_mk (continuous_const.prodMk hc) hv).prodMk continuous_const)

/-- No point of a tangle has a box coordinate at or before the first left end point. -/
theorem notMem_of_le_a (σ : TangInSimplex τ k q l) (x : V × (Fin (0 + k) → ℝ) × ExtSimplex l)
    (i : Fin (0 + k)) (h : x.2.1 i ≤ (σ.I i).a 0 x.2.2) : x ∉ σ.M := fun hx =>
  absurd h (not_le.2 (σ.subset_box x hx i).1)

/-- A tangle does not run off to infinity in the manifold, also towards the ends of the box. -/
theorem exists_isCompact_superset (σ : TangInSimplex τ k q l) :
    ∃ C : Set V, IsCompact C ∧ ∀ x ∈ σ.M, x.1 ∈ C :=
  ⟨_, σ.isBounded, fun x hx => subset_closure ⟨x, hx, rfl⟩⟩

/-! ### Dimension zero: configurations -/

/-- The members of tangles of dimension zero are finite. -/
theorem finite_member {q : Fin (0 + 0) → ℕ} (σ : TangInSimplex τ 0 q l) (s : ExtSimplex l) :
    (member σ.M s).Finite :=
  σ.finite_member s

/-- With no box direction the tangles at a single parameter are exactly the finite subsets of the
manifold: the compact framed submanifolds of dimension zero. -/
theorem bijOn_finite (q : Fin (0 + 0) → ℕ) :
    Set.BijOn (fun σ : TangInSimplex τ 0 q 0 => Prod.fst '' member σ.M (ExtSimplex.vertex 0))
      Set.univ {S | S.Finite} := by
  refine ⟨fun σ _ => (σ.finite_member _).image _, fun σ _ σ' _ h => ?_, fun S hS => ?_⟩
  · refine TangInSimplex.eq_of_member_eq ?_
    have hinj : Function.Injective (Prod.fst : V × EuclideanSpace ℝ (Fin (0 + 0)) → V) :=
      fun a b hab => Prod.ext hab (PiLp.ext fun i => Fin.elim0 i)
    exact hinj.image_injective h
  · refine ⟨TangInSimplex.straight τ S hS fun i => Fin.elim0 i, Set.mem_univ _, ?_⟩
    ext v
    constructor
    · rintro ⟨q, ⟨hq, -⟩, rfl⟩
      exact hq
    · exact fun hv => ⟨(v, 0), ⟨hv, fun i => Fin.elim0 i⟩, rfl⟩

/-! ### What is not a tangle -/

/-- For `r ≠ 0` no non-empty open subset of `V × ℝ^k` is a member of a family of tangles. -/
theorem member_ne_of_isOpen (hr : r ≠ 0) (σ : TangInSimplex τ k q l) (s : ExtSimplex l)
    (U : Set (V × EuclideanSpace ℝ (Fin (0 + k)))) (hU : IsOpen U) (hne : U.Nonempty) :
    member σ.M s ≠ U :=
  σ.member_ne_of_isOpen hr s hU hne

/-- The integers of the framed line are no tangle of dimension zero. -/
theorem member_ne_integers {q : Fin (0 + 0) → ℕ}
    (σ : TangInSimplex (StableFraming.self (EuclideanSpace ℝ (Fin 1))) 0 q l) (s : ExtSimplex l) :
    member σ.M s ≠ Set.range fun n : ℤ => (EuclideanSpace.single 0 (n : ℝ), 0) := by
  intro h
  have hinf : (Set.range fun n : ℤ => ((EuclideanSpace.single 0 (n : ℝ), 0) :
      EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin (0 + 0)))).Infinite :=
    Set.infinite_range_of_injective fun a b hab => by
      have := congrArg (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin (0 + 0)) =>
        p.1 0) hab
      simpa using this
  exact hinf (h ▸ σ.finite_member s)

/-- A cap tangent to a cut is no tangle: the arc `t = 1/2 + 2 v²` of the framed cup, whose
bottom is horizontal, with the one interval from `0` to `1` around it. -/
theorem M_ne_cap
    (σ : TangInSimplex (StableFraming.self (EuclideanSpace ℝ (Fin 1))) 1 (fun _ => 0) 0)
    (hI : ∀ s, (σ.I 0).a 0 s = 0 ∧ (σ.I 0).b 0 s = 1) :
    σ.M ≠ euclideanOfTotal TangSimplex.cup.M := by
  intro hM
  set s₀ : ExtSimplex 0 := ExtSimplex.vertex 0
  have hx : ((0, fun _ => 1 / 2, s₀) : EuclideanSpace ℝ (Fin 1) × (Fin (0 + 1) → ℝ) × ExtSimplex 0)
      ∈ σ.M := by
    rw [hM]
    constructor <;> norm_num
  have h := σ.cut_submersive 0 0 _ hx (by rw [(hI s₀).1]; norm_num) (by rw [(hI s₀).2]; norm_num)
  rw [familyInChart_euclidean, coordinatesAt_euclidean] at h
  obtain ⟨-, c, F, hc, hF, -, hlift⟩ := h
  set x₀ : Ambient 1 (0 + 1) 0 :=
    Total.toAmbient ((0, fun _ => 1 / 2, s₀) : Total 1 (0 + 1) 0)
  -- the velocity of the arc at its bottom is horizontal
  let γ : ℝ → Ambient 1 (0 + 1) 0 := fun θ => (fun _ => θ, fun _ => 1 / 2 + 2 * θ ^ 2, s₀.1)
  have hγ : HasDerivAt γ (fun _ => 1, fun _ => 0, 0) 0 := by
    refine HasDerivAt.prodMk (hasDerivAt_pi.2 fun _ => hasDerivAt_id 0)
      (HasDerivAt.prodMk (hasDerivAt_pi.2 fun _ => ?_) (hasDerivAt_const _ _))
    simpa using (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul 2).const_add (1 / 2)
  have hker : fderiv ℝ F x₀ (fun _ => 1, fun _ => 0, 0) = 0 := by
    refine hF.fderiv_velocity_eq_zero hγ ?_ ?_
    · simp [γ, Total.toAmbient]
      rfl
    · have hsmall : ∀ᶠ θ in nhds (0 : ℝ), 1 / 2 + 2 * θ ^ 2 < 1 :=
        (Continuous.tendsto (by fun_prop : Continuous fun θ : ℝ => 1 / 2 + 2 * θ ^ 2) 0).eventually
          (eventually_lt_nhds (by norm_num))
      filter_upwards [hsmall] with θ hθ
      refine ⟨(fun _ => θ, fun _ => 1 / 2 + 2 * θ ^ 2, s₀), ?_, rfl⟩
      show (WithLp.toLp 2 fun _ => θ, _, s₀) ∈ σ.M
      rw [hM]
      exact ⟨rfl, hθ⟩
  obtain ⟨e, he, hew⟩ := hlift (fun _ => 1, 0) ⟨Submodule.mem_top, Submodule.zero_mem _⟩
  have hrk := LinearMap.finrank_range_add_finrank_ker
    (fderiv ℝ F x₀ : Ambient 1 (0 + 1) 0 →ₗ[ℝ] Fin c → ℝ)
  have hs : Function.Surjective (fderiv ℝ F x₀) := hF.2.1
  rw [LinearMap.range_eq_top.2 hs, finrank_top, finrank_ambient, finrank_fin_fun] at hrk
  rw [finrank_ambient] at hc
  have h1 : finrank ℝ
      (LinearMap.ker (fderiv ℝ F x₀ : Ambient 1 (0 + 1) 0 →ₗ[ℝ] Fin c → ℝ)) = 1 := by omega
  obtain ⟨a, ha⟩ := exists_smul_eq_of_finrank_eq_one h1
    (x := ⟨(fun _ => 1, fun _ => 0, 0), LinearMap.mem_ker.2 hker⟩)
    (fun h0 => by simpa using congrFun (congrArg (fun z => z.1.1) h0) 0)
    ⟨e, LinearMap.mem_ker.2 he⟩
  have ht : e.2.1 0 = 1 := congrFun (congrArg Prod.fst hew) ⟨0, le_rfl⟩
  have he' : a • ((fun _ => 1, fun _ => 0, 0) : Ambient 1 (0 + 1) 0) = e := congrArg Subtype.val ha
  rw [← he'] at ht
  simp at ht

/-- A cup with its bottom between the cuts is a tangle: the arc `t = 1/2 + 2 v²` with the
intervals `[0, 1/4]` and `[3/4, 1]`, none of which holds the height `1/2` of the horizontal
tangent.  So cuts are transversal over the intervals only. -/
theorem exists_cup_between :
    ∃ σ : TangInSimplex (StableFraming.self (EuclideanSpace ℝ (Fin 1))) 1 (fun _ => 1) 0,
      σ.M = euclideanOfTotal TangSimplex.cup.M ∧
        ((0, fun _ => 1 / 2, ExtSimplex.vertex 0) :
          EuclideanSpace ℝ (Fin 1) × (Fin (0 + 1) → ℝ) × ExtSimplex 0) ∈ σ.M ∧
        ∀ (j : Fin 2) (s : ExtSimplex 0), (σ.I 0).b j s < 1 / 2 ∨ 1 / 2 < (σ.I 0).a j s := by
  refine ⟨TangInSimplex.ofEuclidean TangSimplex.cup, rfl, ?_, fun j s => ?_⟩
  · constructor <;> norm_num
  · change cupIntervals.b j s < 1 / 2 ∨ 1 / 2 < cupIntervals.a j s
    fin_cases j <;> norm_num

/-! ### The Euclidean case -/

/-- The manifolds of the simplices over `ℝ^r` framed by itself are those of the simplices of the
framed tangles in `ℝ^r`, with the same intervals and, pointwise, the same homotopies. -/
theorem euclideanEquiv_spec
    (σ : TangInSimplex (StableFraming.self (EuclideanSpace ℝ (Fin r))) k q l) :
    (TangInSimplex.euclideanEquiv σ).I = σ.I ∧
      (∀ x : Total r (0 + k) l,
        x ∈ (TangInSimplex.euclideanEquiv σ).M ↔ (WithLp.toLp 2 x.1, x.2) ∈ σ.M) ∧
      Function.Bijective (TangInSimplex.euclideanEquiv
        (r := r) (k := k) (q := q) (l := l)) :=
  ⟨rfl, fun _ => Iff.rfl, Equiv.bijective _⟩

/-- For `ℝ^r` framed by itself a framing starts at the normal plane of the member, read in
`ℝ^(r+k)`. -/
theorem framing_zero_self
    (σ : TangInSimplex (StableFraming.self (EuclideanSpace ℝ (Fin r))) k q l) (s : ExtSimplex l)
    (x : member σ.M s) :
    ((σ.framing s).toFun x 0).toSubmodule =
      (tangentSpace (euclideanPair r (0 + k) '' member σ.M s)
        (euclideanPair r (0 + k) x.1))ᗮ := by
  rw [(σ.framing s).map_zero]
  have h := gaussPlane_boxFraming_self (euclideanPair r (0 + k) '' member σ.M s) x.1
  rw [Set.preimage_image_eq _ (euclideanPair r (0 + k)).injective,
    StableFraming.gaussPlane_self] at h
  exact h

/-- The framing of the manifold enters.  For `ℝ^r` framed by an automorphism `A` a framing starts
at the orthogonal complement of the image of the tangent space of the member under `A × id`. -/
theorem mem_framing_zero_const_iff
    (A : EuclideanSpace ℝ (Fin r) ≃L[ℝ] EuclideanSpace ℝ (Fin r))
    (σ : TangInSimplex (StableFraming.const (𝓡 r)
      ((ContinuousLinearEquiv.prodUnique ℝ (EuclideanSpace ℝ (Fin r)) (Fin 0 → ℝ)).trans A)) k q l)
    (s : ExtSimplex l) (x : member σ.M s) (u : EuclideanSpace ℝ (Fin r ⊕ Fin (0 + k))) :
    u ∈ ((σ.framing s).toFun x 0).toSubmodule ↔
      ∀ w ∈ tangentSpace (euclideanPair r (0 + k) '' member σ.M s)
          (euclideanPair r (0 + k) x.1),
        inner ℝ (euclideanPair r (0 + k)
          (A ((euclideanPair r (0 + k)).symm w).1, ((euclideanPair r (0 + k)).symm w).2)) u = 0 := by
  rw [(σ.framing s).map_zero, StableFraming.gaussPlane, Submodule.mem_orthogonal]
  have key : ∀ v : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin (0 + k)),
      v ∈ (tangentSpaceAt ((𝓡 r).prod (𝓡 (0 + k))) (member σ.M s) x.1 :
          Submodule ℝ (EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin (0 + k)))) ↔
        euclideanPair r (0 + k) v ∈ tangentSpace (euclideanPair r (0 + k) '' member σ.M s)
          (euclideanPair r (0 + k) x.1) := fun v => by
    have h := mem_tangentSpaceAt_euclideanProd (N := euclideanPair r (0 + k) '' member σ.M s) x.1 v
    rwa [Set.preimage_image_eq _ (euclideanPair r (0 + k)).injective] at h
  constructor
  · intro h w hw
    refine h _ ⟨((euclideanPair r (0 + k)).symm w, 0), ⟨(key _).2 ?_, Submodule.mem_top⟩, rfl⟩
    simpa using hw
  · rintro h _ ⟨⟨v, z⟩, ⟨hv, -⟩, rfl⟩
    have h1 := h _ ((key v).1 hv)
    exact (congrArg (fun w : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin (0 + k)) =>
        inner ℝ (euclideanPair r (0 + k) (A w.1, w.2)) u)
      ((euclideanPair r (0 + k)).symm_apply_apply v)).symm.trans h1

/-- A tilted line `x = c y`, `c ≠ 0`, in the framed line times an interval is a tangle whose
framing is not constant in time. -/
theorem exists_framing_zero_ne_one (c : ℝ) (hc : c ≠ 0) :
    ∃ σ : TangInSimplex (StableFraming.self (EuclideanSpace ℝ (Fin 1))) 1 (fun _ => 1) 0,
      ∀ s, (member σ.M s).Nonempty ∧
        ∀ x : member σ.M s, (σ.framing s).toFun x 0 ≠ (σ.framing s).toFun x 1 := by
  refine ⟨TangInSimplex.ofEuclidean (TangSimplex.tilted c _ 0), fun s => ⟨⟨0, ?_⟩, fun x => ?_⟩⟩
  · show (euclideanPair 1 (0 + 1) 0) ∈ fibre (TangSimplex.tilted c (fun _ => 1) 0).M s
    rw [TangSimplex.mem_fibre_tilted_iff]
    simp
  · exact TangSimplex.framing_zero_ne_one_of_fibre_eq_line
      (TangSimplex.tilted c (fun _ => 1) 0) s hc (Set.ext fun v => by
      rw [TangSimplex.mem_fibre_tilted_iff]
      constructor
      · rintro ⟨h1, h3⟩
        have := h3 0
        norm_num at this
        exact ⟨h1, this⟩
      · rintro ⟨h1, h3⟩
        refine ⟨h1, fun i => ?_⟩
        obtain rfl : i = 0 := Fin.ext (by simp)
        norm_num
        exact h3) ⟨euclideanPair 1 (0 + 1) x.1, x.2⟩

end Sanity

end TangInSimplex

end HigherTangle
