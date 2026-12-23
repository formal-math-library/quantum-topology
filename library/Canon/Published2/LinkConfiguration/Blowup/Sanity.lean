/-
Tests for the compactified configuration space of a Jacobi diagram on a link.
-/
import Canon.Jacobi.KnotCompactification.Sanity
import Canon.Lemmas.Jacobi.Compactification.Direction
import Canon.Lemmas.Knot.Stereographic
import Canon.Published2.LinkConfiguration.Blowup
import Canon.Published2.LinkIntegral.Integral.Sanity

/-!
# Tests for `Canon.Published2.LinkConfiguration.Blowup`

For a diagram on one circle the records are those of a knot, and the compactification is the part of
that of the knot which belongs to the cyclic order of the legs.  It is compact, contains the
configurations, of which it distinguishes any two, and keeps a unit vector for every set of at least
two vertices.  For a chord between two components there is nothing to add: the configurations are
already compact.
-/

namespace Published2.LinkConfiguration.BlowupSanity

open Jacobi Jacobi.Diagram Jacobi.Compactification LinkIntegral Set
open scoped Manifold

/-! ### Knots -/

/-- Property: for a diagram on one circle the record is that of a configuration on a knot. -/
theorem blowupMap_knot {t s : ℕ} (G : Diagram (Fin t) (Fin s)) (h : G.IsLegLinked)
    (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (x : (Fin s → ℝ) × (Fin t → EuclideanSpace ℝ (Fin 3))) :
    blowupMap (G.toTangleDiagram h) (fun _ => γ) x = knotBlowupMap γ x := by
  have hp : (fun a : Option (Fin t ⊕ Fin s) => a.elim (EuclideanSpace.single 3 1) fun a =>
      (Knot.stereoInv (vertexPoint (G.toTangleDiagram h) (fun _ => γ) x a) :
        EuclideanSpace ℝ (Fin 4))) = spherePosition γ x := by
    funext a
    rcases a with _ | v | l <;> rfl
  exact Prod.ext hp (funext fun A => congrArg (diagonalDirection A) hp)

/-- Property: for a diagram on one circle the compactification is that of its configurations on the
knot. -/
theorem compactification_knot {t s : ℕ} (G : Diagram (Fin t) (Fin s)) (h : G.IsLegLinked)
    (γ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    compactification (G.toTangleDiagram h) (fun _ => γ) =
      closure (knotBlowupMap γ '' G.knotConfigurationDomain γ) := by
  rw [← IntegralSanity.configurationSpace_knot G h γ]
  exact congrArg closure (image_congr fun x _ => blowupMap_knot G h γ x)

/-- Property: with at most two legs there is one cyclic order, and the compactification is that of
the knot. -/
theorem compactification_eq_knotCompactification {t s : ℕ} (hs : s ≤ 2)
    (G : Diagram (Fin t) (Fin s)) (h : G.IsLegLinked) (γ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    compactification (G.toTangleDiagram h) (fun _ => γ) = knotCompactification t s γ := by
  rw [compactification_knot, knotCompactification,
    KnotCompactificationSanity.domain_eq_configurationDomain hs G]

/-! ### General diagrams -/

variable {S : Type} {D : TangleDiagram S} {γ : S → ℝ → EuclideanSpace ℝ (Fin 3)}
  {x : (D.L → ℝ) × (D.V → EuclideanSpace ℝ (Fin 3))}
  {z : (Option (D.V ⊕ D.L) → EuclideanSpace ℝ (Fin 4)) ×
    (Finset (Option (D.V ⊕ D.L)) → Option (D.V ⊕ D.L) → EuclideanSpace ℝ (Fin 4))}

/-- Value: the further point is at the pole. -/
theorem blowupMap_none : (blowupMap D γ x).1 none = EuclideanSpace.single 3 1 :=
  rfl

/-- Value: a vertex is at the image of its point in the sphere. -/
theorem blowupMap_some (a : D.V ⊕ D.L) :
    (blowupMap D γ x).1 (some a) = Knot.stereoInv (vertexPoint D γ x a) :=
  rfl

/-- Vertices with distinct points are at distinct points of the sphere, off the pole. -/
theorem injective_blowupMap (hx : Function.Injective (vertexPoint D γ x)) :
    Function.Injective (blowupMap D γ x).1 := by
  rintro (_ | a) (_ | b) h
  · rfl
  · exact absurd h.symm (Knot.stereoInv_ne_pole _)
  · exact absurd h (Knot.stereoInv_ne_pole _)
  · exact congrArg some (hx (Knot.stereoInv_injective (Subtype.ext h)))

/-- Property: at a set of at least two vertices the compactification keeps a unit vector. -/
theorem isNormalised_of_mem (hz : z ∈ compactification D γ)
    {A : Finset (Option (D.V ⊕ D.L))} (hA : 2 ≤ A.card) :
    ∑ a ∈ A, z.2 A a = 0 ∧ ∑ a ∈ A, ‖z.2 A a‖ ^ 2 = 1 := by
  have hc : Continuous fun z : (Option (D.V ⊕ D.L) → EuclideanSpace ℝ (Fin 4)) ×
      (Finset (Option (D.V ⊕ D.L)) → Option (D.V ⊕ D.L) → EuclideanSpace ℝ (Fin 4)) => z.2 A := by
    fun_prop
  refine closure_minimal ?_ ((isClosed_isNormalised A).preimage hc) hz
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hA
  show IsNormalised A (diagonalDirection A _)
  rw [diagonalDirection_eq]
  exact isNormalised_direction ⟨a, ha, b, hb, fun h => hab (injective_blowupMap hx.2.2 h)⟩

/-- Property: the compactification is compact. -/
theorem isCompact_compactification : IsCompact (compactification D γ) := by
  refine Metric.isCompact_of_isClosed_isBounded isClosed_closure ?_
  refine ((Metric.isBounded_closedBall (x := 0) (r := 1)).subset ?_).closure
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_closedBall_zero_iff, norm_prod_le_iff]
  refine ⟨(pi_norm_le_iff_of_nonneg zero_le_one).2 ?_,
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun A =>
      (pi_norm_le_iff_of_nonneg zero_le_one).2 fun a => ?_⟩
  · rintro (_ | a)
    · simp [blowupMap_none]
    · exact (norm_eq_of_mem_sphere (Knot.stereoInv (vertexPoint D γ x a))).le
  · by_cases ha : a ∈ A
    · by_cases hA : 2 ≤ A.card
      · have h := (isNormalised_of_mem (subset_closure ⟨x, hx, rfl⟩) hA).2
        refine (sq_le_one_iff₀ (norm_nonneg _)).1 ?_
        rw [← h]
        exact Finset.single_le_sum (f := fun i => ‖(blowupMap D γ x).2 A i‖ ^ 2)
          (fun i _ => sq_nonneg _) ha
      · have h0 : (blowupMap D γ x).2 A = 0 :=
          (diagonalDirection_eq _ _).trans (direction_of_card_le_one (by omega) _)
        simp [h0]
    · have h0 : (blowupMap D γ x).2 A a = 0 :=
        (congrFun (diagonalDirection_eq _ _) a).trans (direction_of_not_mem _ ha)
      simp [h0]

/-- The record is continuous at the configurations. -/
theorem continuousAt_blowupMap (hγ : ∀ s, Continuous (γ s))
    (hx : Function.Injective (vertexPoint D γ x)) : ContinuousAt (blowupMap D γ) x := by
  have hp : Continuous fun x => (blowupMap D γ x).1 := by
    refine continuous_pi fun a => ?_
    rcases a with _ | v | l
    · exact continuous_const
    · exact continuous_subtype_val.comp (Knot.continuous_stereoInv.comp
        ((continuous_apply v).comp continuous_snd))
    · exact continuous_subtype_val.comp (Knot.continuous_stereoInv.comp
        ((hγ _).comp ((continuous_apply l).comp continuous_fst)))
  refine hp.continuousAt.prodMk (continuousAt_pi.2 fun A => ?_)
  simp only [diagonalDirection_eq]
  by_cases hA : 2 ≤ A.card
  · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hA
    have h := contDiffAt_direction ⟨a, ha, b, hb, fun h => hab (injective_blowupMap hx h)⟩
    exact h.continuousAt.comp (f := fun x => (blowupMap D γ x).1) hp.continuousAt
  · simp only [direction_of_card_le_one (show A.card ≤ 1 by omega)]
    exact continuousAt_const

/-! ### Links -/

variable {m : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m)

/-- The parameters in one period distinguish the points of a link. -/
theorem eq_of_link {i j : Fin m} {s t : ℝ} (hs : s ∈ Ico 0 (2 * Real.pi))
    (ht : t ∈ Ico 0 (2 * Real.pi)) (h : L i s = L j t) : i = j ∧ s = t := by
  obtain ⟨hij, k, hk⟩ := L.injective h
  refine ⟨hij, ?_⟩
  have hπ := Real.two_pi_pos
  have h1 : (k : ℝ) < 1 := by
    by_contra hlt
    nlinarith [hs.2, ht.1]
  have h2 : (-1 : ℝ) < k := by
    by_contra hlt
    nlinarith [hs.1, ht.2]
  have h0 : k = 0 := by
    norm_cast at h1 h2
    omega
  simpa [h0, sub_eq_zero] using hk

/-- Property: on a link the record distinguishes the configurations. -/
theorem injOn_blowupMap (D : TangleDiagram (Fin m)) :
    InjOn (blowupMap D L) (configurationSpace D L) := by
  intro x hx y hy h
  have hp : ∀ a, vertexPoint D L x a = vertexPoint D L y a := fun a =>
    Knot.stereoInv_injective (Subtype.ext (congrFun (congrArg Prod.fst h) (some a)))
  exact Prod.ext (funext fun l => (eq_of_link L (hx.1 l) (hy.1 l) (hp (Sum.inr l))).2)
    (funext fun v => hp (Sum.inl v))

/-- Value: nothing is added to the configurations of a diagram without trivalent vertices that has
at most one leg on each component, such as the chord between two components. -/
theorem compactification_eq_image (D : TangleDiagram (Fin m)) [IsEmpty D.V]
    (hD : ∀ s, (D.legs s).length ≤ 1) :
    compactification D L = blowupMap D L '' configurationSpace D L := by
  have hlist : ∀ l : List D.L, l.length ≤ 1 → ∀ a ∈ l, ∀ b ∈ l, a = b := by
    rintro (_ | ⟨c, _ | ⟨d, l⟩⟩) hl a ha b hb
    · simp at ha
    · rw [List.mem_singleton.1 ha, List.mem_singleton.1 hb]
    · simp at hl
  have hinj : ∀ x, Function.Injective (vertexPoint D L x) := by
    rintro x (v | a) (w | b) h
    · exact isEmptyElim v
    · exact isEmptyElim v
    · exact isEmptyElim w
    · have hs : D.site a = D.site b := (L.injective h).1
      exact congrArg Sum.inr (hlist _ (hD _) a (D.mem_legs_site a) b (hs ▸ D.mem_legs_site b))
  have hconf : configurationSpace D L = {x | ∀ l, x.1 l ∈ Ico 0 (2 * Real.pi)} := by
    refine Subset.antisymm (fun x hx => hx.1) fun x hx =>
      ⟨hx, fun s => ⟨D.legs s, List.IsRotated.refl _, ?_⟩, hinj x⟩
    have h := hD s
    revert h
    rcases D.legs s with _ | ⟨c, _ | ⟨d, l⟩⟩ <;> simp
  let K : Set ((D.L → ℝ) × (D.V → EuclideanSpace ℝ (Fin 3))) :=
    (univ.pi fun _ => Icc 0 (2 * Real.pi)) ×ˢ univ
  have hK : IsCompact K := (isCompact_univ_pi fun _ => isCompact_Icc).prod isCompact_univ
  have himage : blowupMap D L '' K = blowupMap D L '' configurationSpace D L := by
    refine Subset.antisymm ?_ (image_mono fun x hx =>
      ⟨fun l _ => Ico_subset_Icc_self (hx.1 l), trivial⟩)
    rintro _ ⟨x, hx, rfl⟩
    choose y hy hxy using fun l : D.L =>
      (L.periodic (D.site l)).exists_mem_Ico₀ Real.two_pi_pos (x.1 l)
    refine ⟨(y, x.2), hconf ▸ hy, ?_⟩
    have hp : vertexPoint D L (y, x.2) = vertexPoint D L x := by
      funext a
      rcases a with v | l
      · rfl
      · exact (hxy l).symm
    simp only [blowupMap, hp]
  rw [compactification, ← himage]
  refine (hK.image_of_continuousOn fun x _ => ?_).isClosed.closure_eq
  exact (continuousAt_blowupMap (fun s => (L.contMDiff s).continuous) (hinj x)).continuousWithinAt

end Published2.LinkConfiguration.BlowupSanity
