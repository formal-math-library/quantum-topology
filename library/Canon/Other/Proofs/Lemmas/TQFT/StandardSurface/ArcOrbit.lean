import Canon.Other.Proofs.Lemmas.CharacterVariety.GoldmanForm
import Canon.Other.Proofs.Lemmas.CharacterVariety.AssociatedSurface.LiftedIdealPoint
import Canon.Other.Proofs.Lemmas.CharacterVariety.Tangent.PointDerivation
import Canon.Other.Proofs.Lemmas.CharacterVariety.Tangent.TwistOrbit
import Canon.Other.Proofs.Lemmas.GroupTheory.SurfaceGroupPairs
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.ArcTwist
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.PresentationFactors
import Canon.Other.Proofs.Lemmas.Topology.FundamentalGroupFG

/-!
# The orbit of the arcs of the standard surface

The twists along the circles about consecutive holes, along those about the last holes of the
lower sheet and along the curves across the holes permute the conjugates of the images of the arcs
under diffeomorphisms. So the traces of finitely many such images generate the coordinate ring of
the fundamental group. Also the standard loops are standard generators of that group.

## Main results

* `Canon.StandardSurface.isTwistInvariant_arcClasses`;
* `Canon.StandardSurface.exists_finite_orbit_adjoin_eq_top`;
* `Canon.StandardSurface.presentation_injective`,
  `Canon.StandardSurface.isStandardSurfaceGenerators_loops`.
-/

noncomputable section

open scoped Manifold ContDiff MatrixGroups
open Canon.CharacterVariety Canon.CharacterVariety.HandlebodyDensity
open Canon.CharacterVariety.CharacterRigidity Canon.SurfaceWord

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction

variable {g : ℕ}

variable (g) in
/-- The conjugates of the images of the arcs and of their inverses under diffeomorphisms fixing
the base point. -/
def arcClasses : Set (FundamentalGroup (Surface g) (base g)) :=
  {w | ∃ (ψ : Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface g) (hb : ψ (base g) = base g) (k : ℕ), k < g ∧
    ∃ c, w = c * loopAction ψ hb ((loops g).s k) * c⁻¹ ∨
      w = c * (loopAction ψ hb ((loops g).s k))⁻¹ * c⁻¹}

/-- A diffeomorphism that acts on the loops as the tuple prescribes is a move. -/
theorem isMove_arcClasses {Q : Tuple (FundamentalGroup (Surface g) (base g))}
    (T : Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface g) (hT : T (base g) = base g)
    (hx : ∀ l < g, loopAction T hT ((loops g).x l) = Q.x l)
    (hs : ∀ l < g, loopAction T hT ((loops g).s l) = Q.s l) :
    (loops g).IsMove g (arcClasses g) Q := by
  refine ⟨loopAction T hT, hx, hs, ?_⟩
  rintro w ⟨ψ, hb, k, hk, c, h⟩
  refine ⟨ψ.trans T, by simp [hb, hT], k, hk, loopAction T hT c, ?_⟩
  rcases h with rfl | rfl
  · left; simp only [map_mul, map_inv, loopAction_trans ψ T hb hT]
  · right; simp only [map_mul, map_inv, loopAction_trans ψ T hb hT]

/-- The twists along the circle about consecutive holes act as range twists. -/
theorem loopAction_twist_range {i j : ℕ} (h : i < j) (hj : j ≤ g) (n : ℤ) (l : ℕ) :
    loopAction (twist g h hj n) (twist_base h hj n) ((loops g).x l) =
        ((loops g).rangeTwist i j ((loops g).rangeProd i j ^ (-n))).x l ∧
      loopAction (twist g h hj n) (twist_base h hj n) ((loops g).s l) =
        ((loops g).rangeTwist i j ((loops g).rangeProd i j ^ (-n))).s l := by
  obtain ⟨hA, hF⟩ := mapOfEq_twist_loops h hj n l
  obtain ⟨hA', -⟩ := mapOfEq_twist_loops h hj n (l + 1)
  rw [Tuple.rangeTwist, Tuple.rangeProd, prefixProd_upperLoop, prefixProd_upperLoop, inv_inv]
  simp only [loopAction, loops, upperLoop, arcLoop, map_mul, map_inv, hA, hA', hF]
  set Ui := crossing g (true, true) (false, true) i with hUi
  set Uj := crossing g (true, true) (false, true) j with hUj
  set U := crossing g (true, true) (false, true) l with hU
  set U' := crossing g (true, true) (false, true) (l + 1) with hU'
  obtain ⟨m, hm⟩ : ∃ m, Ui * Uj⁻¹ = m := ⟨_, rfl⟩
  rw [hm]
  refine ⟨?_, ?_⟩
  · by_cases hl : i ≤ l ∧ l < j
    · rw [if_pos hl, if_pos hl]
      by_cases hl' : l + 1 = j
      · rw [if_neg (show ¬(i ≤ l + 1 ∧ l + 1 < j) by omega),
          show U' = Uj by rw [hU', hUj, hl'], show Uj = m⁻¹ * Ui by rw [← hm]; group]
        group
      · rw [if_pos (show i ≤ l + 1 ∧ l + 1 < j by omega)]
        group
    · rw [if_neg hl, if_neg hl]
      by_cases hl' : l + 1 = i
      · rw [if_pos (show i ≤ l + 1 ∧ l + 1 < j by omega), show U' = Ui by rw [hU', hUi, hl']]
        group
      · rw [if_neg (show ¬(i ≤ l + 1 ∧ l + 1 < j) by omega)]
  · split_ifs <;> group

/-- The twists across the holes and along the circles about them keep the classes of the arcs. -/
theorem isTwistInvariant_arcClasses (g : ℕ) :
    (loops g).IsTwistInvariant g (arcClasses g) where
  seed k hk := ⟨Diffeomorph.refl (𝓡 2) (Surface g) ∞, rfl, k, hk, 1, Or.inr (by
    rw [loopAction_refl, one_mul, inv_one, mul_one])⟩
  conj c w hw := by
    obtain ⟨ψ, hb, k, hk, d, rfl | rfl⟩ := hw
    · exact ⟨ψ, hb, k, hk, c * d, Or.inl (by group)⟩
    · exact ⟨ψ, hb, k, hk, c * d, Or.inr (by group)⟩
  arc k hk := isMove_arcClasses _ (arcTwist_base (s := false) hk 1)
    (fun l hl => by
      rw [(loopAction_arcTwist hk 1 hl).1]
      simp only [Tuple.arcTwist, Function.update_apply]
      split_ifs with h
      · subst h; simp [Tuple.arcValue]
      · exact one_mul _)
    fun l hl => (loopAction_arcTwist hk 1 hl).2
  arcInv k hk := isMove_arcClasses _ (arcTwist_base (s := false) hk (-1))
    (fun l hl => by
      rw [(loopAction_arcTwist hk (-1) hl).1]
      simp only [Tuple.arcTwistInv, Function.update_apply]
      split_ifs with h
      · subst h; group
      · exact one_mul _)
    fun l hl => (loopAction_arcTwist hk (-1) hl).2
  range i j h hj := isMove_arcClasses _ (twist_base h hj (-1))
    (fun l _ => by simpa using (loopAction_twist_range h hj (-1) l).1)
    fun l _ => by simpa using (loopAction_twist_range h hj (-1) l).2
  rangeInv i j h hj := isMove_arcClasses _ (twist_base h hj 1)
    (fun l _ => by simpa using (loopAction_twist_range h hj 1 l).1)
    fun l _ => by simpa using (loopAction_twist_range h hj 1 l).2
  outerZero := by
    obtain ⟨T, hT, -, h⟩ := exists_diffeomorph_twist (g := g) (τ := .outer 0) (Nat.zero_le g)
    exact isMove_arcClasses T hT (fun l hl => (h l hl).1) fun l hl => (h l hl).2
  outerInv k hk := by
    obtain ⟨T, hT, -, h⟩ := exists_diffeomorph_twist (g := g) (τ := .outer k) hk.le
    have hT' : T.symm (base g) = base g := by
      conv_lhs => rw [← hT]
      exact T.symm_apply_apply _
    have hinv : ∀ w, loopAction T.symm hT' (loopAction T hT w) = w := fun w => by
      rw [← loopAction_trans T T.symm hT hT']
      simp only [Diffeomorph.self_trans_symm, loopAction_refl]
    set m := suffixProd g (loops g).y k
    have hm : loopAction T hT m = m := by
      show loopAction T hT ((prefixProd (loops g).y k)⁻¹ * prefixProd (loops g).y g) = _
      rw [map_mul, map_inv, Tuple.map_prefixProd_y (fun l hl => (h l hl).1)
          (fun l hl => (h l hl).2) hk.le,
        Tuple.map_prefixProd_y (fun l hl => (h l hl).1) (fun l hl => (h l hl).2) le_rfl]
      exact Twist.center_act (τ := .outer k) hk.le (Commute.refl m)
    refine isMove_arcClasses T.symm hT' (fun l hl => ?_) fun l hl => ?_
    · conv_lhs => rw [show (loops g).x l = loopAction T hT ((loops g).x l) from (h l hl).1.symm]
      exact hinv _
    · have e := congrArg (loopAction T.symm hT') (h l hl).2
      have em : loopAction T.symm hT' m = m := by
        conv_lhs => rw [← hm]
        exact hinv m
      rw [hinv] at e
      simp only [Twist.self, Twist.act, Twist.center] at e ⊢
      split_ifs with hkl
      · rw [if_pos hkl, map_mul, em] at e
        exact eq_inv_mul_of_mul_eq e.symm
      · rwa [if_neg hkl, eq_comm] at e

/-- The presentation takes the generators to the standard loops. -/
theorem presentation_of (p : Fin g × Fin 2) :
    presentation g (PresentedGroup.of p) = (loops g).standard g p := by
  show representationOfTuple (loops g) relation_loops (PresentedGroup.of p) = _
  unfold representationOfTuple
  exact PresentedGroup.toGroup.of _

/-- The trace of a conjugate is the trace. -/
theorem regularTraceFunction_conj_loop {π : Type} [Group π] (c w : π) :
    regularTraceFunction π (c * w * c⁻¹) = regularTraceFunction π w := by
  rw [Tangent.regularTraceFunction_mul_comm, inv_mul_cancel_left]

variable (g) in
/-- The traces of the images of finitely many standard loops across the holes under
diffeomorphisms generate the coordinate ring. -/
theorem exists_finite_orbit_adjoin_eq_top :
    ∃ (n : ℕ) (k : Fin n → Fin g) (ψ : Fin n → Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface g)
      (hb : ∀ j, ψ j (base g) = base g),
      Algebra.adjoin ℂ (Set.range fun j =>
        regularTraceFunction (FundamentalGroup (Surface g) (base g))
          (loopAction (ψ j) (hb j) ((loops g).standard g (k j, 0)))) = ⊤ := by
  classical
  let π := FundamentalGroup (Surface g) (base g)
  have hgen : Subgroup.closure (((loops g).x '' Set.Iio g) ∪ ((loops g).s '' Set.Iio g)) = ⊤ := by
    set H := Subgroup.closure (((loops g).x '' Set.Iio g) ∪ ((loops g).s '' Set.Iio g))
    have hx : ∀ l < g, (loops g).x l ∈ H :=
      fun l hl => Subgroup.subset_closure (Or.inl ⟨l, hl, rfl⟩)
    have hs : ∀ l < g, (loops g).s l ∈ H :=
      fun l hl => Subgroup.subset_closure (Or.inr ⟨l, hl, rfl⟩)
    have hp : ∀ k ≤ g, prefixProd (loops g).x k ∈ H := fun k => by
      induction k with
      | zero => exact fun _ => H.one_mem
      | succ k ih => exact fun hk => H.mul_mem (ih (by omega)) (hx k hk)
    refine eq_top_iff.2 fun w _ => ?_
    obtain ⟨u, rfl⟩ := presentation_surjective w
    refine PresentedGroup.generated_by _ (H.comap (presentation g)) (fun p => ?_) u
    show presentation g (PresentedGroup.of p) ∈ H
    rw [presentation_of]
    refine H.mul_mem (H.mul_mem (hp _ p.1.2.le) ?_) (H.inv_mem (hp _ p.1.2.le))
    split_ifs
    exacts [hs _ p.1.2, hx _ p.1.2]
  let ι := Σ' (k : Fin g) (ψ : Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface g), ψ (base g) = base g
  let f : ι → coordinateRing π := fun p =>
    regularTraceFunction π (loopAction p.2.1 p.2.2 ((loops g).standard g (p.1, 0)))
  have htop : Algebra.adjoin ℂ (Set.range f) = ⊤ := by
    refine eq_top_iff.2 ((Tangent.adjoin_traces_of_isTwistInvariant relation_loops hgen
      (isTwistInvariant_arcClasses g)).ge.trans (Algebra.adjoin_mono ?_))
    rintro _ ⟨_, ⟨ψ, hb, k, hk, c, h⟩, rfl⟩
    refine ⟨⟨⟨k, hk⟩, ψ, hb⟩, ?_⟩
    rcases h with rfl | rfl <;>
      simp only [f, π, Tuple.standard, if_true, map_mul, map_inv, regularTraceFunction_conj_loop,
        Tangent.regularTraceFunction_inv]
  have key : ∀ x ∈ Algebra.adjoin ℂ (Set.range f),
      ∃ s : Finset ι, x ∈ Algebra.adjoin ℂ (f '' s) := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact ⟨{i}, Algebra.subset_adjoin ⟨i, by simp, rfl⟩⟩
    | algebraMap r => exact ⟨∅, Subalgebra.algebraMap_mem _ r⟩
    | add x y _ _ hx hy =>
      obtain ⟨s, hs⟩ := hx; obtain ⟨t, ht⟩ := hy
      exact ⟨s ∪ t, Subalgebra.add_mem _
        (Algebra.adjoin_mono (Set.image_mono (by simp)) hs)
        (Algebra.adjoin_mono (Set.image_mono (by simp)) ht)⟩
    | mul x y _ _ hx hy =>
      obtain ⟨s, hs⟩ := hx; obtain ⟨t, ht⟩ := hy
      exact ⟨s ∪ t, Subalgebra.mul_mem _
        (Algebra.adjoin_mono (Set.image_mono (by simp)) hs)
        (Algebra.adjoin_mono (Set.image_mono (by simp)) ht)⟩
  have : Group.FG π := fundamentalGroup_fg (𝓡 2)
  obtain ⟨t, ht⟩ := (finiteType_coordinateRing_of_fg (G := π)).out
  choose s hs using fun x => key x (htop ▸ Algebra.mem_top)
  let u := t.biUnion s
  refine ⟨u.card, fun j => (u.equivFin.symm j).1.1, fun j => (u.equivFin.symm j).1.2.1,
    fun j => (u.equivFin.symm j).1.2.2, eq_top_iff.2 (ht.ge.trans (Algebra.adjoin_le ?_))⟩
  intro x hx
  refine Algebra.adjoin_mono ?_ (hs x)
  rintro _ ⟨i, hi, rfl⟩
  exact ⟨u.equivFin ⟨i, Finset.mem_biUnion.2 ⟨x, hx, hi⟩⟩, by simp [f, π]⟩

/-- The standard surface group is the fundamental group of the standard surface. -/
theorem presentation_injective (g : ℕ) : Function.Injective (presentation g) := by
  refine (injective_iff_map_eq_one _).2 fun w hw => ?_
  by_contra h
  obtain ⟨f, hf⟩ := exists_hom_freeGroup_orientableWord g h
  obtain ⟨σ, hσ⟩ := exists_injective_freeGroup (Fin 2)
  obtain ⟨σ', hσ'⟩ := exists_comp_presentation
    (((Matrix.SpecialLinearGroup.map (Int.castRingHom ℂ)).comp σ).comp f)
  have e : Matrix.SpecialLinearGroup.map (Int.castRingHom ℂ) (σ (f w)) = 1 := by
    rw [← MonoidHom.comp_apply, ← MonoidHom.comp_apply, ← hσ', MonoidHom.comp_apply, hw, map_one]
  refine hf (hσ ?_)
  rw [map_one]
  ext a b
  have := congrArg (fun M : SL(2, ℂ) => M.1 a b) e
  fin_cases a <;> fin_cases b <;> simpa using this

/-- The standard loops are standard generators of the fundamental group. -/
theorem isStandardSurfaceGenerators_loops (g : ℕ) :
    IsStandardSurfaceGenerators (fun i => (loops g).standard g (i, 0))
      (fun i => (loops g).standard g (i, 1)) := by
  have e : (FreeGroup.lift fun p : Fin g × Fin 2 =>
      ![(loops g).standard g (p.1, 0), (loops g).standard g (p.1, 1)] p.2) =
      (presentation g).comp (PresentedGroup.mk {orientableWord g}) := by
    refine FreeGroup.ext_hom _ _ fun ⟨i, j⟩ => ?_
    rw [FreeGroup.lift_apply_of, MonoidHom.comp_apply]
    refine Eq.trans ?_ (presentation_of (i, j)).symm
    fin_cases j <;> rfl
  refine ⟨?_, ?_⟩
  · rw [e, MonoidHom.coe_comp]
    exact presentation_surjective.comp (QuotientGroup.mk'_surjective _)
  · rw [e]
    ext w
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply,
      map_eq_one_iff _ (presentation_injective g)]
    exact PresentedGroup.mk_eq_one_iff

/-- A diffeomorphism takes the standard loops to standard generators. -/
theorem isStandardSurfaceGenerators_loopAction (ψ : Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface g)
    (hb : ψ (base g) = base g) :
    IsStandardSurfaceGenerators (fun i => loopAction ψ hb ((loops g).standard g (i, 0)))
      (fun i => loopAction ψ hb ((loops g).standard g (i, 1))) := by
  have hb' : ψ.symm (base g) = base g := by
    conv_lhs => rw [← hb]
    exact ψ.symm_apply_apply _
  refine (isStandardSurfaceGenerators_loops g).map
    (f := loopAction ψ hb) ⟨Function.LeftInverse.injective (g := loopAction ψ.symm hb') fun w => ?_,
      Function.RightInverse.surjective (g := loopAction ψ.symm hb') fun w => ?_⟩
  · rw [← loopAction_trans ψ ψ.symm hb hb']
    simp only [Diffeomorph.self_trans_symm, loopAction_refl]
  · rw [← loopAction_trans ψ.symm ψ hb' hb]
    simp only [Diffeomorph.symm_trans_self, loopAction_refl]

end Canon.StandardSurface

end
