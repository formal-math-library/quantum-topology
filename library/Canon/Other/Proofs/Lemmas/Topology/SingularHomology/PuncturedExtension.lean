import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Germs
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.TrivialTwist
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.TwistOfCocycle
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Twisted.FlatBox
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Twisted.Annihilator
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.LocallyConstant.Basic

/-!
# The degree of a cocycle around a set with flat boxes

A cocycle on the complement of a set with flat boxes that is exact on the punctured boxes extends
to the whole space, so that it vanishes on the cycles that bound there. Exactness on one punctured
box spreads along a preconnected set. So if an integral cocycle takes the value one on a cycle
bounding in the whole space, its sum along every small loop around the set is `±1`.

## Main results

* `Canon.linearCombination_eq_zero_of_exact_on_boxes`
* `Canon.isUnit_sum_loop`
-/

noncomputable section

open Finsupp Set Topology

namespace Canon

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R] {D V : Set X}

/-- A cyclic cover of a set makes it path connected. -/
lemma IsCyclicCover.isPathConnected {U : Fin 4 → Set X} (hU : IsCyclicCover U) :
    IsPathConnected (⋃ i, U i) := by
  have hp : ∀ i, IsPathConnected (U i) := fun i ↦ by
    have := (hU.isConvexPiece i).contractibleSpace ((hU.inter_nonempty i).mono inter_subset_left)
    exact isPathConnected_iff_pathConnectedSpace.2 inferInstance
  have h12 : ((U 0 ∪ U 1) ∩ U 2).Nonempty := (hU.inter_nonempty 1).mono
    (inter_subset_inter_left _ subset_union_right)
  have h23 : ((U 0 ∪ U 1 ∪ U 2) ∩ U 3).Nonempty := (hU.inter_nonempty 2).mono
    (inter_subset_inter_left _ subset_union_right)
  rw [iUnion_fin_four]
  exact (((hp 0).union (hp 1) (hU.inter_nonempty 0)).union (hp 2) h12).union (hp 3) h23

/-- A punctured flat box at a point of the set is path connected. -/
lemma IsFlatBox.isPathConnected_compl (hV : IsFlatBox D V) (hne : (V ∩ D).Nonempty) :
    IsPathConnected (Subtype.val ⁻¹' V : Set ↥Dᶜ) := by
  obtain ⟨U, hU, hUV, -⟩ := hV.exists_cyclicCover hne
  exact hUV ▸ hU.isPathConnected

section Spread

variable {θ : EdgeTwist ↥Dᶜ R}

/-- A potential near one point of the set gives one on every punctured box at it. -/
theorem exists_potential_of_isFlatBox (hV : IsFlatBox D V) {x : X} (hx : x ∈ V ∩ D) {O : Set X}
    (hO : O ∈ 𝓝 x) {w : ↥Dᶜ → Rˣ} (hw : θ.IsPotential (Subtype.val ⁻¹' O) w) :
    ∃ w', θ.IsPotential (Subtype.val ⁻¹' V) w' := by
  obtain ⟨U, hU, hUV, hloop⟩ := hV.exists_cyclicCover ⟨x, hx⟩
  obtain ⟨γ, hγ, hγO⟩ := hloop x hx O hO
  rw [← hUV]
  refine EdgeTwist.exists_potential_of_prod_eq_one hU hγ ?_
  rw [Fin.prod_univ_four, hw _ (hγO 0), hw _ (hγO 1), hw _ (hγO 2), hw _ (hγO 3), (hγ 0).2,
    (hγ 1).2, (hγ 2).2, (hγ 3).2]
  simp [div_mul_div_cancel]

/-- Along a preconnected set potentials on punctured boxes spread from one box to all. -/
theorem exists_potential_of_isPreconnected (hDconn : IsPreconnected D) (hD : HasFlatBoxes D)
    {V₀ : Set X} (hV₀ : IsFlatBox D V₀) (hne₀ : (V₀ ∩ D).Nonempty)
    (h₀ : ∃ w, θ.IsPotential (Subtype.val ⁻¹' V₀) w) (hV : IsFlatBox D V)
    (hne : (V ∩ D).Nonempty) : ∃ w, θ.IsPotential (Subtype.val ⁻¹' V) w := by
  by_contra hbad
  let good : Set X := ⋃₀ {B | IsFlatBox D B ∧ ∃ w, θ.IsPotential (Subtype.val ⁻¹' B) w}
  let bad : Set X := ⋃₀ {B | IsFlatBox D B ∧ ¬ ∃ w, θ.IsPotential (Subtype.val ⁻¹' B) w}
  obtain ⟨x, hxD, ⟨B, ⟨hB, w, hw⟩, hxB⟩, B', ⟨hB', hno⟩, hxB'⟩ :=
    hDconn good bad (isOpen_sUnion fun B hB ↦ hB.1.1) (isOpen_sUnion fun B hB ↦ hB.1.1)
      (fun x hx ↦ by
        obtain ⟨B, -, hxB, hB⟩ := hD x hx univ Filter.univ_mem
        by_cases h : ∃ w, θ.IsPotential (Subtype.val ⁻¹' B) w
        exacts [Or.inl ⟨B, ⟨hB, h⟩, hxB⟩, Or.inr ⟨B, ⟨hB, h⟩, hxB⟩])
      (hne₀.elim fun x hx ↦ ⟨x, hx.2, V₀, ⟨hV₀, h₀⟩, hx.1⟩)
      (hne.elim fun x hx ↦ ⟨x, hx.2, V, ⟨hV, hbad⟩, hx.1⟩)
  exact hno (exists_potential_of_isFlatBox hB' ⟨hxB', hxD⟩ (hB.1.mem_nhds hxB) hw)

end Spread

section Extension

/-- A function on a set is a primitive of a one-cochain there when the values of the cochain on
the paths in the set are its differences. -/
def IsPrimitiveOn (φ : SingularSimplex X 1 → R) (A : Set X) (ψ : X → R) : Prop :=
  ∀ γ : SingularSimplex X 1, range γ ⊆ A →
    φ γ = ψ (γ (simplexVertex 0)) - ψ (γ (simplexVertex 1))

/-- A cocycle of the complement that is exact on punctured boxes around every point of the set
vanishes on the cycles bounding in the space. -/
theorem linearCombination_eq_zero_of_exact_on_boxes (hDc : IsClosed D) (hD : HasFlatBoxes D)
    {φ : SingularSimplex ↥Dᶜ 1 → R} (hφ : (EdgeTwist.trivial ↥Dᶜ R).coboundary 1 φ = 0)
    (hex : ∀ V : Set X, IsFlatBox D V → (V ∩ D).Nonempty →
      ∃ ψ, IsPrimitiveOn φ (Subtype.val ⁻¹' V) ψ)
    {z : TwistedChains ↥Dᶜ R 1} {c : TwistedChains X R 2}
    (hc : (EdgeTwist.trivial X R).boundary 1 c = pushTwisted R (subtypeInclusion Dᶜ) 1 z) :
    linearCombination R φ z = 0 := by
  classical
  choose V hxV hV using fun a : D ↦ (hD a a.2 univ Filter.univ_mem).imp fun _ h ↦ h.2
  choose ψ hψ using fun a : D ↦ hex (V a) (hV a) ⟨a, hxV a, a.2⟩
  -- near a point of `D` two primitives differ by a constant
  have hconst : ∀ (a : D) (d : D), (a : X) ∈ V d → ∃ r : R, ∃ O ∈ 𝓝 (a : X),
      ∀ y : ↥Dᶜ, (y : X) ∈ O → ψ d y - ψ a y = r := fun a d had ↦ by
    obtain ⟨B, hBsub, haB, hB⟩ := hD a a.2 (V d ∩ V a)
      (((hV d).1.inter (hV a).1).mem_nhds ⟨had, hxV a⟩)
    have hpc := hB.isPathConnected_compl ⟨a, haB, a.2⟩
    obtain ⟨q, hq⟩ := hpc.nonempty
    refine ⟨ψ d q - ψ a q, B, hB.1.mem_nhds haB, fun y hy ↦ ?_⟩
    obtain ⟨p, hp⟩ := hpc.joinedIn y hy q hq
    have hr : range (pathSimplex p.toContinuousMap) ⊆ Subtype.val ⁻¹' B := by
      rintro _ ⟨t, rfl⟩; exact hp _
    have h1 := hψ d _ (hr.trans (preimage_mono (hBsub.trans inter_subset_left)))
    have h2 := hψ a _ (hr.trans (preimage_mono (hBsub.trans inter_subset_right)))
    have hs :
      pathSimplex p.toContinuousMap (simplexVertex 0) = y := by simp [pathSimplex, simplexVertex]
    have he :
      pathSimplex p.toContinuousMap (simplexVertex 1) = q := by simp [pathSimplex, simplexVertex]
    rw [hs, he] at h1 h2
    linear_combination h2 - h1
  choose r O hO hr using hconst
  let Ψ : D → X → R := fun d x ↦
    if hx : x ∈ D then (if hd : x ∈ V d then r ⟨x, hx⟩ d hd else 0) else ψ d ⟨x, hx⟩
  have hΨW : ∀ d (y : ↥Dᶜ), Ψ d y = ψ d y := fun d y ↦ dif_neg y.2
  have hΨD : ∀ d (a : D) (h : (a : X) ∈ V d), Ψ d a = r a d h := fun d a h ↦ by
    simp only [Ψ, dif_pos a.2, dif_pos h]
  have hdense : ∀ (a : D) (N : Set X), N ∈ 𝓝 (a : X) → ∃ y : ↥Dᶜ, (y : X) ∈ N := fun a N hN ↦ by
    obtain ⟨B, hBN, haB, hB⟩ := hD a a.2 N hN
    obtain ⟨y, hy⟩ := (hB.isPathConnected_compl ⟨a, haB, a.2⟩).nonempty
    exact ⟨y, hBN hy⟩
  -- two primitives differ by a constant along every path
  have hpath : ∀ d e : D, ∀ γ : SingularSimplex X 1, range γ ⊆ V d ∩ V e →
      Ψ d (γ (simplexVertex 0)) - Ψ e (γ (simplexVertex 0)) =
        Ψ d (γ (simplexVertex 1)) - Ψ e (γ (simplexVertex 1)) := by
    intro d e γ hγ
    have : PreconnectedSpace (ClosedSimplex 1) :=
      Subtype.preconnectedSpace (convex_stdSimplex ℝ _).isPreconnected
    suffices IsLocallyConstant fun t ↦ Ψ d (γ t) - Ψ e (γ t) from
      this.apply_eq_of_preconnectedSpace _ _
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun t ↦ ?_
    by_cases ht : γ t ∈ D
    · obtain ⟨hd, he⟩ := hγ ⟨t, rfl⟩
      let a : D := ⟨γ t, ht⟩
      set N := O a d hd ∩ O a e he
      have hN : N ∈ 𝓝 (a : X) := Filter.inter_mem (hO a d hd) (hO a e he)
      have hval : ∀ y : ↥Dᶜ, (y : X) ∈ N → Ψ d y - Ψ e y = r a d hd - r a e he := fun y hy ↦ by
        rw [hΨW, hΨW, ← hr a d hd y hy.1, ← hr a e he y hy.2]; ring
      filter_upwards [γ.continuous.continuousAt.preimage_mem_nhds (interior_mem_nhds.2 hN)]
        with s hs
      rw [show γ t = (a : X) from rfl, hΨD d a hd, hΨD e a he]
      by_cases hsD : γ s ∈ D
      · obtain ⟨hd', he'⟩ := hγ ⟨s, rfl⟩
        let b : D := ⟨γ s, hsD⟩
        obtain ⟨y, hy⟩ := hdense b (N ∩ (O b d hd' ∩ O b e he')) (Filter.inter_mem
          (mem_interior_iff_mem_nhds.1 hs) (Filter.inter_mem (hO b d hd') (hO b e he')))
        rw [show γ s = (b : X) from rfl, hΨD d b hd', hΨD e b he', ← hval y hy.1, hΨW, hΨW,
          ← hr b d hd' y hy.2.1, ← hr b e he' y hy.2.2]
        ring
      · exact hval ⟨γ s, hsD⟩ (interior_subset hs)
    · obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1
        (γ.continuous.continuousAt.preimage_mem_nhds (hDc.isOpen_compl.mem_nhds ht))
      filter_upwards [Metric.ball_mem_nhds t hρ] with s hs
      have hseg : ∀ u : ClosedSimplex 1, affineSimplex ![t, s] u ∈ Metric.ball t ρ := fun u ↦ by
        rw [Metric.mem_ball, Subtype.dist_eq]
        have hmem := (convex_ball (t : Fin 2 → ℝ) ρ) (Metric.mem_ball_self hρ)
          (show (s : Fin 2 → ℝ) ∈ Metric.ball (t : Fin 2 → ℝ) ρ from hs) (stdSimplex.zero_le u 0)
          (stdSimplex.zero_le u 1) (stdSimplex.add_eq_one u)
        have he : Subtype.val (affineSimplex ![t, s] u) =
            u 0 • (t : Fin 2 → ℝ) + u 1 • (s : Fin 2 → ℝ) := by
          funext i
          show affineSimplex ![t, s] u i = _
          simp [affineSimplex, Fin.sum_univ_two]
          rfl
        rw [he]
        exact Metric.mem_ball.1 hmem
      let σ : SingularSimplex ↥Dᶜ 1 :=
        ⟨fun u ↦ ⟨γ (affineSimplex ![t, s] u), hball (hseg u)⟩,
          (γ.comp (affineSimplex ![t, s])).continuous.subtype_mk _⟩
      have hd := hψ d σ (by rintro _ ⟨u, rfl⟩; exact (hγ ⟨_, rfl⟩).1)
      have he := hψ e σ (by rintro _ ⟨u, rfl⟩; exact (hγ ⟨_, rfl⟩).2)
      rw [← hΨW d, ← hΨW d] at hd
      rw [← hΨW e, ← hΨW e] at he
      simp only [σ, ContinuousMap.coe_mk, affineSimplex_vertex] at hd he
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hd he
      linear_combination hd - he
  -- the extension, on the small simplices
  let Φ : SingularSimplex X 1 → R := fun γ ↦
    if h : range γ ⊆ Dᶜ then φ ⟨fun t ↦ ⟨γ t, h ⟨t, rfl⟩⟩, γ.continuous.subtype_mk _⟩
    else if h' : ∃ d, range γ ⊆ V d then
      Ψ h'.choose (γ (simplexVertex 0)) - Ψ h'.choose (γ (simplexVertex 1))
    else 0
  have hΦ : ∀ d (γ : SingularSimplex X 1), range γ ⊆ V d →
      Φ γ = Ψ d (γ (simplexVertex 0)) - Ψ d (γ (simplexVertex 1)) := by
    intro d γ hγ
    by_cases h : range γ ⊆ Dᶜ
    · rw [show Φ γ = _ from dif_pos h, hψ d _ (by rintro _ ⟨t, rfl⟩; exact hγ ⟨t, rfl⟩),
        ← hΨW, ← hΨW]
      rfl
    · have h' : ∃ d, range γ ⊆ V d := ⟨d, hγ⟩
      simp only [Φ, dif_neg h, dif_pos h']
      linear_combination hpath h'.choose d γ (subset_inter h'.choose_spec hγ)
  have hΦW : ∀ τ : SingularSimplex ↥Dᶜ 1, Φ ((subtypeInclusion Dᶜ).comp τ) = φ τ := fun τ ↦ by
    rw [show Φ ((subtypeInclusion Dᶜ).comp τ) = _ from
      dif_pos (show range _ ⊆ Dᶜ by rintro _ ⟨t, rfl⟩; exact (τ t).2)]
    rfl
  let cover : Option D → Set X := fun o ↦ o.elim Dᶜ V
  obtain ⟨c', hc', hc'Φ⟩ := (EdgeTwist.trivial X R).exists_cocycle_eq_on_small (φ := Φ) (U := cover)
    (fun o ↦ by cases o; exacts [hDc.isOpen_compl, (hV _).1])
    (fun x ↦ if hx : x ∈ D then ⟨some ⟨x, hx⟩, hxV ⟨x, hx⟩⟩ else ⟨none, hx⟩)
    (fun σ hσ ↦ by
      obtain ⟨_ | d, hσ⟩ := hσ
      · let τ : SingularSimplex ↥Dᶜ 2 :=
          ⟨fun t ↦ ⟨σ t, hσ ⟨t, rfl⟩⟩, σ.continuous.subtype_mk _⟩
        have h := congrFun hφ τ
        rw [EdgeTwist.trivial_coboundary_one, ← hΦW, ← hΦW, ← hΦW] at h
        rw [EdgeTwist.trivial_coboundary_one]
        exact h
      · have hv : ∀ i j, (σ.face i) (simplexVertex j) = σ (simplexVertex (i.succAbove j)) :=
          fun i j ↦ congrArg σ (stdSimplex.map_vertex _ _)
        have hf : ∀ i, range (σ.face i) ⊆ V d := fun i ↦
          (range_comp_subset_range _ σ).trans hσ
        rw [EdgeTwist.trivial_coboundary_one, hΦ d _ (hf 0), hΦ d _ (hf 1), hΦ d _ (hf 2)]
        simp only [hv]
        simp only [show (0 : Fin 3).succAbove (0 : Fin 2) = 1 from rfl,
          show (0 : Fin 3).succAbove (1 : Fin 2) = 2 from rfl,
          show (1 : Fin 3).succAbove (0 : Fin 2) = 0 from rfl,
          show (1 : Fin 3).succAbove (1 : Fin 2) = 2 from rfl,
          show (2 : Fin 3).succAbove (0 : Fin 2) = 0 from rfl,
          show (2 : Fin 3).succAbove (1 : Fin 2) = 1 from rfl]
        ring)
  have hpush : linearCombination R c' (pushTwisted R (subtypeInclusion Dᶜ) 1 z) =
      linearCombination R φ z := by
    rw [pushTwisted, lmapDomain_apply, linearCombination_mapDomain]
    congr 2
    funext τ
    rw [Function.comp_apply, hc'Φ _ ⟨none, by rintro _ ⟨t, rfl⟩; exact (τ t).2⟩, hΦW]
  rw [← hpush, ← hc, EdgeTwist.linearCombination_boundary, hc']
  simp

end Extension

section Degree

/-- The unit `1 + a ε` of the dual numbers. -/
def dualUnit (a : R) : (TrivSqZeroExt R R)ˣ where
  val := TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr a
  inv := TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (-a)
  val_inv := by ext <;> simp
  inv_val := by ext <;> simp

/-- The logarithm of a unit of the dual numbers. -/
def dualLog : (TrivSqZeroExt R R)ˣ →* Multiplicative R where
  toFun u := Multiplicative.ofAdd
    (((u⁻¹ : (TrivSqZeroExt R R)ˣ) : TrivSqZeroExt R R).fst * (u : TrivSqZeroExt R R).snd)
  map_one' := by simp
  map_mul' u v := by
    have hu : ((u⁻¹ : (TrivSqZeroExt R R)ˣ) : TrivSqZeroExt R R).fst *
        (u : TrivSqZeroExt R R).fst = 1 := by
      rw [← TrivSqZeroExt.fst_mul, Units.inv_mul, TrivSqZeroExt.fst_one]
    have hv : ((v⁻¹ : (TrivSqZeroExt R R)ˣ) : TrivSqZeroExt R R).fst *
        (v : TrivSqZeroExt R R).fst = 1 := by
      rw [← TrivSqZeroExt.fst_mul, Units.inv_mul, TrivSqZeroExt.fst_one]
    rw [← ofAdd_add]
    congr 1
    simp only [mul_inv_rev, Units.val_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul,
      smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    linear_combination
      (((v⁻¹ : (TrivSqZeroExt R R)ˣ) : TrivSqZeroExt R R).fst * (v : TrivSqZeroExt R R).snd) * hu +
      (((u⁻¹ : (TrivSqZeroExt R R)ˣ) : TrivSqZeroExt R R).fst * (u : TrivSqZeroExt R R).snd) * hv

lemma dualLog_dualUnit_zpow (a : R) (k : ℤ) :
    (dualLog (dualUnit a ^ k)).toAdd = (k : R) * a := by
  rw [map_zpow]
  simp [dualLog, dualUnit]

variable {φ : SingularSimplex ↥Dᶜ 1 → ℤ}
  (hφ : (EdgeTwist.trivial ↥Dᶜ ℤ).coboundary 1 φ = 0)

include hφ in
/-- If an integral cocycle takes the value one on a cycle bounding in the space, its sum along
every loop around a preconnected set with flat boxes is `±1`. -/
theorem isUnit_sum_loop (hDc : IsClosed D) (hDconn : IsPreconnected D) (hD : HasFlatBoxes D)
    {z : TwistedChains ↥Dᶜ ℤ 1} (hz : linearCombination ℤ φ z = 1) {c : TwistedChains X ℤ 2}
    (hc : (EdgeTwist.trivial X ℤ).boundary 1 c = pushTwisted ℤ (subtypeInclusion Dᶜ) 1 z)
    {U : Fin 4 → Set ↥Dᶜ} {γ : Fin 4 → SingularSimplex ↥Dᶜ 1} (hV : IsFlatBox D V)
    (hne : (V ∩ D).Nonempty) (hU : IsCyclicCover U) (hUV : ⋃ i, U i = Subtype.val ⁻¹' V)
    (hγ : IsCyclicLoop U γ) : IsUnit (∑ i, φ (γ i)) := by
  set n := ∑ i, φ (γ i) with hn
  let f := Int.castRingHom (ZMod n.natAbs)
  set u := dualUnit (1 : ZMod n.natAbs)
  let θ := EdgeTwist.ofCocycle (X := ↥Dᶜ) u φ hφ
  have hn0 : (n : ZMod n.natAbs) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd n n.natAbs).2 (Int.natAbs_dvd.2 dvd_rfl)
  have hval : ∀ m : ℤ, ((u ^ m : (TrivSqZeroExt _ _)ˣ) : TrivSqZeroExt (ZMod n.natAbs) _) =
      TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (m : ZMod n.natAbs) := by
    intro m
    induction m using Int.induction_on with
    | zero => simp
    | succ i ih =>
      rw [zpow_add_one, Units.val_mul, ih]
      ext <;> simp [u, dualUnit, add_comm]
    | pred i ih =>
      rw [zpow_sub_one, Units.val_mul, ih]
      ext <;> simp [u, dualUnit]
      ring
  have hprod : ∏ i, θ.val (γ i) = 1 := Units.ext <| by
    show (↑(∏ i, u ^ φ (γ i)) : TrivSqZeroExt (ZMod n.natAbs) (ZMod n.natAbs)) = _
    rw [Fin.prod_univ_four, ← zpow_add, ← zpow_add, ← zpow_add, hval,
      show φ (γ 0) + φ (γ 1) + φ (γ 2) + φ (γ 3) = n by rw [hn, Fin.sum_univ_four], hn0]
    simp
  have h₀ := EdgeTwist.exists_potential_of_prod_eq_one (θ := θ) hU hγ hprod
  rw [hUV] at h₀
  have hex : ∀ B : Set X, IsFlatBox D B → (B ∩ D).Nonempty →
      ∃ ψ, IsPrimitiveOn (fun τ ↦ f (φ τ)) (Subtype.val ⁻¹' B : Set ↥Dᶜ) ψ := fun B hB hBne ↦ by
    obtain ⟨w, hw⟩ := exists_potential_of_isPreconnected hDconn hD hV hne h₀ hB hBne
    refine ⟨fun p ↦ (dualLog (w p)).toAdd, fun τ hτ ↦ ?_⟩
    have h := congrArg (fun v ↦ (dualLog v).toAdd) (hw τ hτ)
    simp only [map_div, toAdd_div] at h
    rw [← h, show θ.val τ = u ^ φ τ from rfl, dualLog_dualUnit_zpow, mul_one]
    rfl
  have hφf : (EdgeTwist.trivial ↥Dᶜ (ZMod n.natAbs)).coboundary 1 (fun τ ↦ f (φ τ)) = 0 :=
    funext fun σ ↦ by
      have h := congrArg f (congrFun hφ σ)
      rw [EdgeTwist.trivial_coboundary_one] at h ⊢
      simpa using h
  have hzero := linearCombination_eq_zero_of_exact_on_boxes (z := mapCoeffs f 1 z)
    (c := mapCoeffs f 2 c) hDc hD hφf hex (by
      rw [← EdgeTwist.trivial_mapRing f, ← boundary_mapCoeffs, hc]
      simp only [pushTwisted, lmapDomain_apply]
      exact (mapDomain_mapRange _ _ _ (map_zero f) (map_add f)).symm)
  have hcast : linearCombination (ZMod n.natAbs) (fun τ ↦ f (φ τ)) (mapCoeffs f 1 z) = f 1 := by
    rw [← hz]
    simp only [linearCombination_apply, Finsupp.sum, smul_eq_mul, map_sum, map_mul]
    exact Finsupp.sum_mapRange_index (g := z) (hf := map_zero f) (h := fun τ a ↦ a * f (φ τ))
      (by simp)
  rw [hzero, map_one] at hcast
  rw [Int.isUnit_iff_natAbs_eq]
  by_contra h1
  rcases Nat.lt_or_ge n.natAbs 2 with h | h
  · rw [show n.natAbs = 0 by omega] at hcast
    exact zero_ne_one hcast
  · have : Fact (1 < n.natAbs) := ⟨h⟩
    exact zero_ne_one hcast

end Degree

end Canon
