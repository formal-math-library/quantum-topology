import Canon.Other.Proofs.Lemmas.StableHomotopy.ConeHomotopies

/-!
# Loops in a mapping cone

A loop of the target that is null in the cone is, one level up and up to homotopy, the image of
the collapse of a null homotopy; a loop of the cone with null collapse is one level up homotopic
to a loop of the target. These are the stage-level forms of exactness of the cone sequence.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

namespace Spectrum

open scoped unitInterval Topology
open CategoryTheory Topology.Homotopy

variable {E F : Spectrum} {n m : ℕ}

/-- A homotopy of loops as a family over the cube. -/
theorem exists_cubeFamily {X : Type} [TopologicalSpace X] {x : X} {M : Type} {f g : Ω^ M X x}
    (h : GenLoop.Homotopic f g) : ∃ G : C(I × (M → I), X),
      (∀ y, G (0, y) = f y) ∧ (∀ y, G (1, y) = g y) ∧
        ∀ u, ∀ y ∈ Cube.boundary M, G (u, y) = x := by
  obtain ⟨H⟩ := h
  exact ⟨⟨fun p => H p, map_continuous H⟩, H.apply_zero, H.apply_one,
    fun u y hy => (H.eq_fst u hy).trans (f.2 y hy)⟩

/-- Two families over the cube glued along the first coordinate into a loop. -/
def gluedLoop {X : Type} [TopologicalSpace X] {x : X} (A B : C(I × (Fin m → I), X))
    (hmid : ∀ y, A (1, y) = B (0, y)) (h₀ : ∀ y, A (0, y) = x) (h₁ : ∀ y, B (1, y) = x)
    (hA : ∀ u, ∀ y ∈ Cube.boundary (Fin m), A (u, y) = x)
    (hB : ∀ u, ∀ y ∈ Cube.boundary (Fin m), B (u, y) = x) : Ω^ (Fin (m + 1)) X x :=
  ⟨⟨fun y => if (y 0 : ℝ) ≤ 1 / 2 then A (firstHalf (y 0), Fin.tail y)
      else B (secondHalf (y 0), Fin.tail y), by
    have ht : Continuous fun y : Fin (m + 1) → I => Fin.tail y :=
      continuous_pi fun i => continuous_apply i.succ
    refine Continuous.if_le (A.continuous.comp (((map_continuous firstHalf).comp
      (continuous_apply 0)).prodMk ht)) (B.continuous.comp (((map_continuous secondHalf).comp
      (continuous_apply 0)).prodMk ht)) (by fun_prop) continuous_const fun y hy => ?_
    show A (firstHalf (y 0), Fin.tail y) = B (secondHalf (y 0), Fin.tail y)
    rw [firstHalf_of_ge hy.ge, secondHalf_of_le hy.le]
    exact hmid _⟩, fun y ⟨i, hi⟩ => by
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · rcases hi with hi | hi
      · show (if _ then _ else _) = x
        rw [if_pos (by norm_num [hi]), hi, firstHalf_zero]
        exact h₀ _
      · show (if _ then _ else _) = x
        rw [if_neg (by norm_num [hi]), hi, secondHalf_one]
        exact h₁ _
    · show (if _ then _ else _) = x
      split_ifs
      · exact hA _ _ ⟨j, hi⟩
      · exact hB _ _ ⟨j, hi⟩⟩

/-- A loop of the target that is null in the cone has, one level up and up to homotopy, the image
of a loop of the source. -/
theorem exists_mapLoop_homotopic_adjointLoop (φ : E ⟶ F)
    (f : Ω^ (Fin m) (F.space n) (F.base n))
    (hf : GenLoop.Homotopic (mapLoop (cofibreInclusion φ) f) GenLoop.const) :
    ∃ e : Ω^ (Fin (m + 1)) (E.space (1 + n)) (E.base (1 + n)),
      GenLoop.Homotopic (mapLoop φ e) (F.adjointLoop firstHalf (by
        rintro t (rfl | rfl) <;> simp) f) := by
  obtain ⟨K, hK0', hK1', hKb⟩ : ∃ K : C(I × (Fin m → I), CofibreSpace φ n),
      (∀ y, K (0, y) = coneTarget φ n (f y)) ∧ (∀ y, K (1, y) = coneTarget φ n (F.base n)) ∧
        ∀ u, ∀ y ∈ Cube.boundary (Fin m), K (u, y) = coneTarget φ n (F.base n) :=
    exists_cubeFamily hf
  have ht : Continuous fun y : Fin (m + 1) → I => Fin.tail y :=
    continuous_pi fun i => continuous_apply i.succ
  refine ⟨⟨⟨fun y => coneCollapse φ n (K (y 0, Fin.tail y)),
    (coneCollapse φ n).continuous.comp (K.continuous.comp ((continuous_apply 0).prodMk ht))⟩,
    fun y ⟨i, hi⟩ => ?_⟩, ?_⟩
  · show coneCollapse φ n (K (y 0, Fin.tail y)) = E.base (1 + n)
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · rcases hi with hi | hi
      · rw [hi, hK0', coneCollapse_coneTarget]
      · rw [hi, hK1', coneCollapse_coneTarget]
    · exact (congrArg (coneCollapse φ n) (hKb _ _ ⟨j, hi⟩)).trans (coneCollapse_coneTarget φ _)
  let U : I × (Fin (m + 1) → I) → F.space (1 + n) := fun q =>
    if (q.2 0 : ℝ) ≤ q.1 / 2 then F.adjointApp n (f (Fin.tail q.2)) (firstHalf (q.2 0))
    else coneSqueezeMap φ n
      (q.1, K (timeOf (((q.2 0 : ℝ) - q.1 / 2) / (1 - q.1 / 2)), Fin.tail q.2))
  have hden : ∀ u : I, (1 : ℝ) - u / 2 ≠ 0 := fun u => by
    have := u.2.2
    intro h
    linarith
  have htail : Continuous fun q : I × (Fin (m + 1) → I) => Fin.tail q.2 := ht.comp continuous_snd
  have h0 : Continuous fun q : I × (Fin (m + 1) → I) => (q.2 0 : ℝ) :=
    continuous_subtype_val.comp ((continuous_apply 0).comp continuous_snd)
  have hu : Continuous fun q : I × (Fin (m + 1) → I) => (q.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have hU : Continuous U := by
    refine Continuous.if_le ?_ ?_ h0 (hu.div_const 2) fun q hq => ?_
    · exact (F.continuous_adjointApp n).comp ((f.1.continuous.comp htail).prodMk
        ((map_continuous firstHalf).comp ((continuous_apply 0).comp continuous_snd)))
    · exact (coneSqueezeMap φ n).continuous.comp (continuous_fst.prodMk (K.continuous.comp
        ((continuous_timeOf.comp ((h0.sub (hu.div_const 2)).div
          (continuous_const.sub (hu.div_const 2)) fun q => hden q.1)).prodMk htail)))
    · rw [hq, sub_self, zero_div, timeOf_of_le le_rfl, hK0']
      refine congrArg (F.adjointApp n (f (Fin.tail q.2))) ?_
      show timeOf (2 * (q.2 0 : ℝ)) = q.1
      rw [hq, show (2 : ℝ) * ((q.1 : ℝ) / 2) = q.1 by ring, timeOf_coe]
  refine ⟨⟨⟨⟨U, hU⟩, fun y => ?_, fun y => ?_⟩, fun u y hy => Eq.trans ?_
    ((mapLoop φ (_ : Ω^ (Fin (m + 1)) (E.space (1 + n)) (E.base (1 + n)))).2 y hy).symm⟩⟩
  · show (if (y 0 : ℝ) ≤ ((0 : I) : ℝ) / 2 then _ else _) =
      φ.app (1 + n) (coneCollapse φ n (K (y 0, Fin.tail y)))
    dsimp only
    split_ifs with hy
    · have e : y 0 = 0 := Subtype.ext (le_antisymm (by simpa using hy) (y 0).2.1)
      rw [e, hK0', coneCollapse_coneTarget, φ.map_base]
      exact adjointApp_ends n _ (.inl firstHalf_zero)
    · rw [coneSqueezeMap_zero]
      simp
  · show (if (y 0 : ℝ) ≤ ((1 : I) : ℝ) / 2 then _ else _) =
      F.adjointApp n (f (Fin.tail y)) (firstHalf (y 0))
    split_ifs with hy
    · rfl
    · rw [coneSqueezeMap_one, adjointApp_ends n _ (.inr (firstHalf_of_ge ?_))]
      rw [Set.Icc.coe_one] at hy
      linarith
  · obtain ⟨i, hi⟩ := hy
    show (if (y 0 : ℝ) ≤ (u : ℝ) / 2 then _ else _) = F.base (1 + n)
    dsimp only
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · rcases hi with hi | hi
      · rw [hi, if_pos (by have := u.2.1; rw [Set.Icc.coe_zero]; linarith)]
        exact adjointApp_ends n _ (.inl firstHalf_zero)
      · rw [hi, if_neg (by have := u.2.2; rw [Set.Icc.coe_one]; linarith), Set.Icc.coe_one,
          div_self (hden u), timeOf_of_ge le_rfl, hK1', coneSqueezeMap_base]
    · split_ifs
      · exact (congrArg (fun z => F.adjointApp n z _) (f.2 (Fin.tail y) ⟨j, hi⟩)).trans
          (adjointApp_base n _)
      · exact (congrArg (fun c => coneSqueezeMap φ n (u, c)) (hKb _ _ ⟨j, hi⟩)).trans
          (coneSqueezeMap_base φ u)

/-- A loop of the cone with null collapse is, one level up and up to homotopy, a loop of the
target. -/
theorem exists_mapLoop_cofibreInclusion_homotopic (φ : E ⟶ F)
    (L : Ω^ (Fin m) ((cofibre φ).space n) ((cofibre φ).base n))
    (hL : GenLoop.Homotopic (collapseLoop φ L) GenLoop.const) :
    ∃ f : Ω^ (Fin (m + 1)) (F.space (1 + n)) (F.base (1 + n)),
      GenLoop.Homotopic (mapLoop (cofibreInclusion φ) f)
        ((cofibre φ).adjointLoop ⟨fun t => σ (firstHalf t),
          unitInterval.continuous_symm.comp (map_continuous firstHalf)⟩
          (by rintro t (rfl | rfl) <;> simp) L) := by
  let L' : (Fin m → I) → CofibreSpace φ n := fun y => L y
  have hL' : Continuous L' := L.1.continuous
  have hLb : ∀ y ∈ Cube.boundary (Fin m), L' y = coneTarget φ n (F.base n) := L.2
  obtain ⟨K, hK0', hK1', hKb⟩ : ∃ K : C(I × (Fin m → I), E.space (1 + n)),
      (∀ y, K (0, y) = coneCollapse φ n (L' y)) ∧ (∀ y, K (1, y) = E.base (1 + n)) ∧
        ∀ u, ∀ y ∈ Cube.boundary (Fin m), K (u, y) = E.base (1 + n) :=
    exists_cubeFamily hL
  let A : C(I × (Fin m → I), F.space (1 + n)) :=
    ⟨fun p => coneSqueezeMap φ n (σ p.1, L' p.2), (coneSqueezeMap φ n).continuous.comp
      ((unitInterval.continuous_symm.comp continuous_fst).prodMk (hL'.comp continuous_snd))⟩
  let B : C(I × (Fin m → I), F.space (1 + n)) := (φ.app (1 + n)).comp K
  let f : Ω^ (Fin (m + 1)) (F.space (1 + n)) (F.base (1 + n)) := gluedLoop A B
    (fun y => by
      show coneSqueezeMap φ n (σ 1, L' y) = φ.app (1 + n) (K (0, y))
      rw [unitInterval.symm_one, coneSqueezeMap_zero, hK0'])
    (fun y => by
      show coneSqueezeMap φ n (σ 0, L' y) = F.base (1 + n)
      rw [unitInterval.symm_zero, coneSqueezeMap_one])
    (fun y => (congrArg (φ.app (1 + n)) (hK1' y)).trans (φ.map_base _))
    (fun u y hy => (congrArg (fun c => coneSqueezeMap φ n (σ u, c)) (hLb y hy)).trans
      (coneSqueezeMap_base φ _))
    fun u y hy => (congrArg (φ.app (1 + n)) (hKb u y hy)).trans (φ.map_base _)
  have ht : Continuous fun y : Fin (m + 1) → I => Fin.tail y :=
    continuous_pi fun i => continuous_apply i.succ
  let M₀ : Ω^ (Fin (m + 1)) ((cofibre φ).space (1 + n)) ((cofibre φ).base (1 + n)) :=
    ⟨⟨fun y => pushTurnMap φ n ((0, y 0), L' (Fin.tail y)), (pushTurnMap φ n).continuous.comp
      ((continuous_const.prodMk (continuous_apply 0)).prodMk (hL'.comp ht))⟩,
      fun y ⟨i, hi⟩ => by
        show pushTurnMap φ n ((0, y 0), L' (Fin.tail y)) = coneTarget φ (1 + n) (F.base (1 + n))
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · exact pushTurnMap_ends φ _ _ hi _
        · rw [hLb _ ⟨j, hi⟩, pushTurnMap_base]⟩
  let U : I × (Fin (m + 1) → I) → CofibreSpace φ (1 + n) := fun q =>
    if (q.2 0 : ℝ) ≤ 1 / 2 then coneTarget φ (1 + n) (A (firstHalf (q.2 0), Fin.tail q.2))
    else coneMap φ (1 + n)
      (timeOf (min (2 * (q.1 : ℝ)) 1 * secondHalf (q.2 0)),
        K (timeOf (min (2 - 2 * (q.1 : ℝ)) 1 * secondHalf (q.2 0)), Fin.tail q.2))
  have htail : Continuous fun q : I × (Fin (m + 1) → I) => Fin.tail q.2 := ht.comp continuous_snd
  have hU : Continuous U := by
    refine Continuous.if_le ((coneTarget φ (1 + n)).continuous.comp (A.continuous.comp
      (((map_continuous firstHalf).comp ((continuous_apply 0).comp continuous_snd)).prodMk
        htail))) ((coneMap φ (1 + n)).continuous.comp (Continuous.prodMk (by fun_prop)
        (K.continuous.comp ((by fun_prop : Continuous fun q : I × (Fin (m + 1) → I) =>
          timeOf (min (2 - 2 * (q.1 : ℝ)) 1 * secondHalf (q.2 0))).prodMk htail))))
      (by fun_prop) continuous_const fun q hq => ?_
    rw [firstHalf_of_ge hq.ge, secondHalf_of_le hq.le, Set.Icc.coe_zero, mul_zero, mul_zero,
      timeOf_of_le le_rfl, hK0', coneMap_zero]
    show coneTarget φ (1 + n) (coneSqueezeMap φ n (σ 1, L' _)) = _
    rw [unitInterval.symm_one, coneSqueezeMap_zero]
  have first : GenLoop.Homotopic (mapLoop (cofibreInclusion φ) f) M₀ := by
    refine ⟨⟨⟨⟨U, hU⟩, fun y => ?_, fun y => ?_⟩,
      fun u y hy => Eq.trans ?_ ((mapLoop (cofibreInclusion φ) f).2 y hy).symm⟩⟩
    · show (if _ then _ else _) = coneTarget φ (1 + n) (if _ then _ else _)
      split_ifs
      · rfl
      · norm_num [timeOf_of_le]
        exact coneMap_zero φ _
    · show (if _ then _ else _) = pushTurnMap φ n ((0, y 0), L' (Fin.tail y))
      split_ifs with hy
      · exact (pushTurnMap_zero_left φ hy _).symm
      · rw [pushTurnMap_zero_right φ (not_le.1 hy).le]
        norm_num [timeOf_of_le, hK0']
    · obtain ⟨i, hi⟩ := hy
      show (if _ then _ else _) = coneTarget φ (1 + n) (F.base (1 + n))
      dsimp only
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · rcases hi with hi | hi
        · rw [if_pos (by norm_num [hi]), hi, firstHalf_zero]
          show coneTarget φ (1 + n) (coneSqueezeMap φ n (σ 0, _)) = _
          rw [unitInterval.symm_zero, coneSqueezeMap_one]
        · rw [if_neg (by norm_num [hi]), hi, secondHalf_one]
          rcases le_total (1 / 2) (u : ℝ) with hu | hu
          · rw [min_eq_right (show (1 : ℝ) ≤ 2 * u by linarith), Set.Icc.coe_one, one_mul,
              timeOf_of_ge le_rfl, coneMap_one]
          · rw [min_eq_right (show (1 : ℝ) ≤ 2 - 2 * u by linarith), Set.Icc.coe_one, one_mul,
              timeOf_of_ge le_rfl, hK1', coneMap_base]
      · split_ifs
        · exact congrArg (coneTarget φ (1 + n)) ((congrArg (fun c => coneSqueezeMap φ n (_, c))
            (hLb _ ⟨j, hi⟩)).trans (coneSqueezeMap_base φ _))
        · exact (congrArg (fun x => coneMap φ (1 + n) (_, x)) (hKb _ _ ⟨j, hi⟩)).trans
            (coneMap_base φ _)
  refine ⟨f, first.trans (homotopic_of_turn L (pushTurnMap φ n) _ _ (fun y => rfl)
    (fun y => pushTurnMap_one φ (y 0) _) fun u t c hc => ?_)⟩
  rcases or_assoc.2 hc with ht | hc
  · exact pushTurnMap_ends φ u t ht c
  · subst hc
    exact pushTurnMap_base φ u t

end Spectrum

end StableHomotopy

end Canon

end
