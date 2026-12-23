import Canon.Skein.CharacterVariety.Casson
import Canon.Topology.ThreeManifold.HeegaardSplitting.Sanity
import Canon.Models.ClosedBallThree

noncomputable section

open Set Metric
open scoped Manifold MatrixGroups

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "𝕊³" => Metric.sphere (0 : E4) 1

namespace HeegaardSanity

/-- The Heegaard genus of `S³` is `0`.
Catalogue: qt-not-heegaard-genus. -/
theorem heegaardGenus_sphere : heegaardGenus 𝕊³ = 0 :=
  le_antisymm ((iInf₂_le 0 sphere_has_genus_zero_splitting).trans_eq Nat.cast_zero) bot_le

/-- Degenerate: the empty space has no Heegaard splitting, so its Heegaard genus is `⊤`.
Catalogue: qt-not-heegaard-genus. -/
theorem heegaardGenus_empty : heegaardGenus Empty = ⊤ := by
  refine iInf_eq_top.2 fun g => iInf_eq_top.2 fun ⟨S⟩ => ?_
  have hp : EuclideanSpace.single (1 : Fin 3) (1 : ℝ) ∈ standardHandlebody g := by
    refine ⟨by simp, fun k => ?_⟩
    have hg : (1 : ℝ) ≤ g := by exact_mod_cast k.pos
    have h1 : 1 / (2 * g : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have h2 : 0 ≤ 1 / (2 * g : ℝ) := by positivity
    have hx0 : (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 0 = 0 := by simp
    have hx1 : (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 1 = 1 := by simp
    rw [hx0, hx1]
    nlinarith [sq_nonneg (0 - ((2 * (k : ℝ) + 1) / g - 1)), mul_le_mul h1 h1 h2 zero_le_one]
  exact (S.innerHomeo.symm ⟨_, hp⟩).1.elim

/-- The Heegaard genus of the double of the genus-`g` handlebody is at most `g`.
Catalogue: qt-not-heegaard-genus. -/
theorem heegaardGenus_handlebodyDouble_le (g : ℕ) : heegaardGenus (handlebodyDouble g) ≤ g :=
  iInf₂_le g (nonempty_doubleSplitting g)

end HeegaardSanity

namespace GluingSanity

/-- Characterisation: in `M₁ ∪_Σ M₂`, `i₁ s` and `i₂ s` are the same point.
Catalogue: qt-def-connected-sum-gluing-of-3-manifolds-along-a-boundary-surface. -/
theorem glued_plus_eq_minus {S M₁ M₂ : Type*} [TopologicalSpace S] [TopologicalSpace M₁]
    [TopologicalSpace M₂] [ChartedSpace (EuclideanHalfSpace 3) M₁]
    [ChartedSpace (EuclideanHalfSpace 3) M₂] (e : BoundaryGluing S M₁ M₂) (s : S) :
    (Quot.mk (GlueRel e.plus e.minus) (.inl (e.plus s)) : e.Glued) = Quot.mk _ (.inr (e.minus s)) :=
  Quot.sound ⟨s, rfl, rfl⟩

/-- Characterisation: every boundary point of `M₂` is glued to a point of `M₁`.
Catalogue: qt-def-connected-sum-gluing-of-3-manifolds-along-a-boundary-surface. -/
theorem boundary_minus_glued {S M₁ M₂ : Type*} [TopologicalSpace S] [TopologicalSpace M₁]
    [TopologicalSpace M₂] [ChartedSpace (EuclideanHalfSpace 3) M₁]
    [ChartedSpace (EuclideanHalfSpace 3) M₂] (e : BoundaryGluing S M₁ M₂) (y : M₂)
    (hy : y ∈ (𝓡∂ 3).boundary M₂) :
    ∃ x : M₁, (Quot.mk (GlueRel e.plus e.minus) (.inr y) : e.Glued) = Quot.mk _ (.inl x) := by
  rw [← e.range_minus] at hy
  obtain ⟨s, rfl⟩ := hy
  exact ⟨e.plus s, (Quot.sound ⟨s, rfl, rfl⟩).symm⟩

/-- `M₁` is a part of the glued manifold: no two of its points are glued.
Catalogue: qt-def-connected-sum-gluing-of-3-manifolds-along-a-boundary-surface. -/
theorem injective_inl {S M₁ M₂ : Type*} [TopologicalSpace S]
    [TopologicalSpace M₁] [TopologicalSpace M₂] [ChartedSpace (EuclideanHalfSpace 3) M₁]
    [ChartedSpace (EuclideanHalfSpace 3) M₂] (e : BoundaryGluing S M₁ M₂) :
    Function.Injective fun x => (Quot.mk (GlueRel e.plus e.minus) (.inl x) : e.Glued) := by
  classical
  let F : M₁ ⊕ M₂ → M₁ ⊕ M₂ :=
    Sum.elim .inl fun y => if h : ∃ s, e.minus s = y then .inl (e.plus h.choose) else .inr y
  have hF a b (h : GlueRel e.plus e.minus a b) : F a = F b := by
    obtain ⟨s, rfl, rfl⟩ := h
    have hs : ∃ s', e.minus s' = e.minus s := ⟨s, rfl⟩
    change _ = dite _ _ _
    rw [dif_pos hs, e.isClosedEmbedding_minus.injective hs.choose_spec]
    rfl
  exact fun x y h => Sum.inl_injective (congrArg (Quot.lift F hF) h)

/-- `M₂` is a part of the glued manifold: no two of its points are glued.
Catalogue: qt-def-connected-sum-gluing-of-3-manifolds-along-a-boundary-surface. -/
theorem injective_inr {S M₁ M₂ : Type*} [TopologicalSpace S]
    [TopologicalSpace M₁] [TopologicalSpace M₂] [ChartedSpace (EuclideanHalfSpace 3) M₁]
    [ChartedSpace (EuclideanHalfSpace 3) M₂] (e : BoundaryGluing S M₁ M₂) :
    Function.Injective fun y => (Quot.mk (GlueRel e.plus e.minus) (.inr y) : e.Glued) := by
  classical
  let F : M₁ ⊕ M₂ → M₁ ⊕ M₂ :=
    Sum.elim (fun x => if h : ∃ s, e.plus s = x then .inr (e.minus h.choose) else .inl x) .inr
  have hF a b (h : GlueRel e.plus e.minus a b) : F a = F b := by
    obtain ⟨s, rfl, rfl⟩ := h
    have hs : ∃ s', e.plus s' = e.plus s := ⟨s, rfl⟩
    change dite _ _ _ = _
    rw [dif_pos hs, e.isClosedEmbedding_plus.injective hs.choose_spec]
    rfl
  exact fun x y h => Sum.inr_injective (congrArg (Quot.lift F hF) h)

/-- Non-instance: gluing two lines at `0` does not identify the points `1` of the two lines.
Catalogue: qt-def-connected-sum-gluing-of-3-manifolds-along-a-boundary-surface. -/
theorem glueRel_not_collapse :
    Quot.mk (GlueRel (fun _ : Unit => (0 : ℝ)) (fun _ => (0 : ℝ))) (.inl 1) ≠
      Quot.mk _ (.inr 1) := by
  intro h
  have := congrArg (Quot.lift (Sum.elim id Neg.neg) (by
    rintro _ _ ⟨s, rfl, rfl⟩; simp)) h
  norm_num at this

end GluingSanity

namespace Skein.SL2CassonSanity

lemma eval_single (q : ℂˣ × ℂˣ) (a : ℤ × ℤ) (c : ℂ) :
    TorusCoverRing.eval q (AddMonoidAlgebra.single a c) =
      c * ((q.1 ^ a.1 * q.2 ^ a.2 : ℂˣ) : ℂ) := by
  simp [TorusCoverRing.eval]

lemma mem_torusVanishingIdeal {V : Set (ℂˣ × ℂˣ)} {f : TorusCoverRing} :
    f ∈ torusVanishingIdeal V ↔ ∀ q ∈ V, TorusCoverRing.eval q f = 0 := by
  simp [torusVanishingIdeal, Submodule.mem_iInf, RingHom.mem_ker]

/-- If `V ⊆ {m = 1}`, `W ⊆ {l = 1}` and both contain `(1, 1)`, then `#(V ∩ W) = 1`. -/
theorem torusIntersectionNumber_eq_one {V W : Set (ℂˣ × ℂˣ)} (hV : ∀ q ∈ V, q.2 = 1)
    (hW : ∀ q ∈ W, q.1 = 1) (hV1 : (1 : ℂˣ × ℂˣ) ∈ V) (hW1 : (1 : ℂˣ × ℂˣ) ∈ W) :
    torusIntersectionNumber V W = 1 := by
  have hJ : torusVanishingIdeal V ⊔ torusVanishingIdeal W =
      RingHom.ker (TorusCoverRing.eval 1) := by
    apply le_antisymm
    · refine sup_le (fun f hf => ?_) (fun f hf => ?_)
      · exact RingHom.mem_ker.2 (mem_torusVanishingIdeal.1 hf 1 hV1)
      · exact RingHom.mem_ker.2 (mem_torusVanishingIdeal.1 hf 1 hW1)
    · intro f hf
      have key : ∀ f : TorusCoverRing, f - AddMonoidAlgebra.single 0 (TorusCoverRing.eval 1 f) ∈
          torusVanishingIdeal V ⊔ torusVanishingIdeal W := by
        intro f
        induction f using AddMonoidAlgebra.induction_linear with
        | zero => simp
        | add f g hf hg =>
          convert Ideal.add_mem _ hf hg using 1
          rw [map_add, AddMonoidAlgebra.single_add]; abel
        | single a c =>
          have h1 : AddMonoidAlgebra.single a c - AddMonoidAlgebra.single (a.1, 0) c ∈
              torusVanishingIdeal V := by
            refine mem_torusVanishingIdeal.2 fun q hq => ?_
            rw [map_sub, eval_single, eval_single, hV q hq]; simp
          have h2 : AddMonoidAlgebra.single (a.1, 0) c - AddMonoidAlgebra.single 0 c ∈
              torusVanishingIdeal W := by
            refine mem_torusVanishingIdeal.2 fun q hq => ?_
            rw [map_sub, eval_single, eval_single, hW q hq]; simp
          have := Ideal.add_mem _ (Ideal.mem_sup_left h1) (Ideal.mem_sup_right h2)
          rw [eval_single]
          convert this using 1
          simp
      simpa [RingHom.mem_ker.1 hf] using key f
  have hs : Function.Surjective (TorusCoverRing.eval 1) := fun c =>
    ⟨AddMonoidAlgebra.single 0 c, by rw [eval_single]; simp⟩
  rw [torusIntersectionNumber, hJ,
    (Ideal.quotientKerAlgEquivOfSurjective hs).toLinearEquiv.rank_eq, Module.rank_self]
  simp

/-- Degenerate: nothing meets the empty set, `#(∅ ∩ W) = 0`.
Catalogue: qt-def-sl-2-c-casson-invariant. -/
theorem torusIntersectionNumber_empty (W : Set (ℂˣ × ℂˣ)) : torusIntersectionNumber ∅ W = 0 := by
  have h : torusVanishingIdeal ∅ = ⊤ := by simp [torusVanishingIdeal]
  have : Subsingleton (TorusCoverRing ⧸ (torusVanishingIdeal ∅ ⊔ torusVanishingIdeal W)) := by
    rw [h, top_sup_eq]; exact Ideal.Quotient.subsingleton_iff.2 rfl
  rw [torusIntersectionNumber, rank_subsingleton']; simp

/-- The lines `{m = 1}` and `{l = 1}` of `ℂ* × ℂ*` meet once, transversally at `(1, 1)`.
Catalogue: qt-def-sl-2-c-casson-invariant. -/
theorem torusIntersectionNumber_lines :
    torusIntersectionNumber {q | q.2 = 1} {q | q.1 = 1} = 1 :=
  torusIntersectionNumber_eq_one (fun _ h => h) (fun _ h => h) rfl rfl

lemma trace_diagonalSL2 (u : ℂˣ) :
    Matrix.trace ((diagonalSL2 u : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) = u + (u : ℂ)⁻¹ := by
  change Matrix.trace (Matrix.SpecialLinearGroup.diag2 (u : ℂ) u.ne_zero).1 = _
  rw [Matrix.SpecialLinearGroup.diag2_coe, Matrix.trace_diagonal, Fin.sum_univ_two]

lemma eq_one_of_add_inv (u : ℂˣ) (h : (u : ℂ) + (u : ℂ)⁻¹ = 2) : u = 1 := by
  have hu := u.ne_zero
  have h2 : ((u : ℂ) - 1) ^ 2 = 0 := by
    field_simp at h; linear_combination h
  ext; simpa [sub_eq_zero] using h2

lemma trace_one_SL2 : Matrix.trace ((1 : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) = 2 := by
  simp

/-- `λ_{SL(2,ℂ)}(S³) = 1`, for `S³` glued from two solid tori `π₁ = ℤ` with meridian and
longitude exchanged (`(m₁, ℓ₁) = (1, t)`, `(m₂, ℓ₂) = (t, 1)`): only the trivial
representation, at `(1, 1)`.
Catalogue: qt-def-sl-2-c-casson-invariant. -/
theorem sl2CassonInvariant_sphere :
    sl2CassonInvariant (1 : Multiplicative ℤ) (.ofAdd 1) (.ofAdd 1) (1 : Multiplicative ℤ) = 1 := by
  have h1 : ∀ (m ℓ : Multiplicative ℤ), (1 : ℂˣ × ℂˣ) ∈ eigenvalueLocus m ℓ := fun m ℓ =>
    ⟨1, by
      change torusTraceCoords _ _ =
        torusTraceCoords (diagonalSL2 (1 : ℂˣ × ℂˣ).1) (diagonalSL2 (1 : ℂˣ × ℂˣ).2)
      simp⟩
  apply torusIntersectionNumber_eq_one _ _ (h1 _ _) (h1 _ _)
  · rintro q ⟨ρ, hρ⟩
    have h := congrFun hρ 1
    change Matrix.trace ((ρ 1 : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.trace ((diagonalSL2 q.2 : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) at h
    rw [map_one, trace_one_SL2, trace_diagonalSL2] at h
    exact eq_one_of_add_inv _ h.symm
  · rintro q ⟨ρ, hρ⟩
    have h := congrFun hρ 0
    change Matrix.trace ((ρ 1 : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.trace ((diagonalSL2 q.1 : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) at h
    rw [map_one, trace_one_SL2, trace_diagonalSL2] at h
    exact eq_one_of_add_inv _ h.symm

end Skein.SL2CassonSanity

namespace BallGluingSanity

attribute [local instance] ClosedBallThree.ballChartedSpace

/-- `S³ = B³ ∪_{S²} B³`: the closed unit ball of `ℝ³` (charted as a 3-manifold with boundary, its
boundary the unit sphere) taken twice, both copies glued along their boundary 2-spheres by the
identity of `S²`; the `Σ = S²` case of Gukov's `M = M₊ ∪_Σ M₋`.
Catalogue: qt-def-connected-sum-gluing-of-3-manifolds-along-a-boundary-surface. -/
def ballGluing :
    BoundaryGluing (sphere (0 : E3) 1) (closedBall (0 : E3) 1) (closedBall (0 : E3) 1) where
  plus := ClosedBallThree.sphereIncl
  minus := ClosedBallThree.sphereIncl
  isClosedEmbedding_plus := ClosedBallThree.isClosedEmbedding_sphereIncl
  isClosedEmbedding_minus := ClosedBallThree.isClosedEmbedding_sphereIncl
  range_plus := ClosedBallThree.range_sphereIncl
  range_minus := ClosedBallThree.range_sphereIncl

end BallGluingSanity
