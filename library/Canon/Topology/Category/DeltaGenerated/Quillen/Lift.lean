import Canon.Topology.Category.DeltaGenerated.Quillen.Cube
import Canon.Topology.Category.DeltaGenerated.Quillen.Pi

universe u

open CategoryTheory Topology Topology.Homotopy unitInterval MorphismProperty

namespace DeltaGeneratedQuillen

/-- An `I`-injective lifts every map of a cube whose boundary is lifted, keeping the boundary. -/
theorem exists_lift_rel_boundary {X Y : DeltaGenerated.{u}} {p : X ⟶ Y} (hp : Igen.{u}.rlp p)
    (n : ℕ) (f : C(Cube.boundary (Fin n), X)) (F : C(I^(Fin n), Y))
    (h : ∀ b : Cube.boundary (Fin n), F b = p.hom.hom (f b)) :
    ∃ L : C(I^(Fin n), X), (∀ b : Cube.boundary (Fin n), L b = f b) ∧ p.hom.hom.comp L = F := by
  have sq : CommSq ((homEquiv _ X).symm f) (bdryIncl.{u} n) p ((homEquiv _ Y).symm F) := ⟨by
    apply (homEquiv _ Y).injective
    rw [homEquiv_comp, homEquiv_bdryIncl_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact ContinuousMap.ext fun b => (h b).symm⟩
  obtain ⟨l⟩ := ((hp _ (ofHoms.mk n)).sq_hasLift sq).exists_lift
  refine ⟨homEquiv _ X l.l, fun b => ?_, ?_⟩
  · have h0 := congrArg (homEquiv _ X) l.fac_left
    rw [homEquiv_bdryIncl_comp, Equiv.apply_symm_apply] at h0
    exact DFunLike.congr_fun h0 b
  · have h1 := congrArg (homEquiv _ Y) l.fac_right
    rw [homEquiv_comp, Equiv.apply_symm_apply] at h1
    exact h1

/-- The point of `Iⁿ⁺¹` with first coordinate `t` and the others `c`. -/
def cubeCons {n : ℕ} (t : I) (c : I^(Fin n)) : I^(Fin (n + 1)) := Fin.cons t c

/-- `cubeCons` at the first coordinate. -/
@[simp]
theorem cubeCons_zero {n : ℕ} (t : I) (c : I^(Fin n)) : cubeCons t c 0 = t := rfl

/-- `cubeCons` at the other coordinates. -/
@[simp]
theorem cubeCons_succ {n : ℕ} (t : I) (c : I^(Fin n)) (k : Fin n) :
    cubeCons t c k.succ = c k := rfl

/-- `cubeCons` is continuous. -/
theorem continuous_cubeCons (n : ℕ) : Continuous fun q : I × I^(Fin n) => cubeCons q.1 q.2 :=
  continuous_pi fun j => by
    cases j using Fin.cases with
    | zero => exact continuous_fst
    | succ k => exact (continuous_apply k).comp continuous_snd

/-- The boundary of `Iⁿ⁺¹`: the first coordinate is an end, or the others lie on `∂Iⁿ`. -/
theorem mem_boundary_succ_iff {n : ℕ} (x : I^(Fin (n + 1))) :
    x ∈ Cube.boundary (Fin (n + 1)) ↔
      (x 0 = 0 ∨ x 0 = 1) ∨ (fun k : Fin n => x k.succ) ∈ Cube.boundary (Fin n) := by
  constructor
  · rintro ⟨j, hj⟩
    cases j using Fin.cases with
    | zero => exact Or.inl hj
    | succ k => exact Or.inr ⟨k, hj⟩
  · rintro (hj | ⟨k, hk⟩)
    · exact ⟨0, hj⟩
    · exact ⟨k.succ, hk⟩

/-- The clamp is the identity on `[0, 1]`. -/
theorem coe_clamp_of_mem {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : (clamp y : ℝ) = y := by
  change ((Set.projIcc 0 1 zero_le_one y : I) : ℝ) = y
  rw [Set.projIcc_of_mem _ ⟨h0, h1⟩]

/-- The clamp sends `0` to `0`. -/
theorem clamp_zero : clamp 0 = 0 := by simpa using clamp_val 0

/-- A weight on a side coordinate: `1` on `[1/3, 2/3]`, `0` at both ends. -/
noncomputable def sideWeight (y : ℝ) : ℝ := min 1 (3 * min y (1 - y))

/-- A weight on the first coordinate: `1` on `[0, 1/2]`, `0` at `1`. -/
noncomputable def topWeight (s : ℝ) : ℝ := min 1 (2 * (1 - s))

/-- The side weight is continuous. -/
@[fun_prop]
theorem continuous_sideWeight : Continuous sideWeight := by
  unfold sideWeight
  fun_prop

/-- The top weight is continuous. -/
@[fun_prop]
theorem continuous_topWeight : Continuous topWeight := by
  unfold topWeight
  fun_prop

/-- The retraction of the cube `Iⁿ⁺¹` onto the cylinder `Iⁿ × I`: the side coordinates are
stretched from `[1/3, 2/3]` onto `I`; the height is twice the first coordinate, damped by the
weights to `0` on the whole boundary. -/
noncomputable def boxRetr (n : ℕ) : C(I^(Fin (n + 1)), (I^(Fin n)) × I) :=
  ⟨fun x => (fun k => clamp (3 * (x k.succ : ℝ) - 1),
    clamp (2 * (x 0 : ℝ) * topWeight (x 0) * ∏ k : Fin n, sideWeight (x k.succ))), by fun_prop⟩

/-- The cylinder `Iⁿ × I` put into the cube `Iⁿ⁺¹` as the box `[0, 1/2] × [1/3, 2/3]ⁿ`. -/
noncomputable def boxIncl (n : ℕ) : C((I^(Fin n)) × I, I^(Fin (n + 1))) :=
  ⟨fun q => cubeCons (clamp ((q.2 : ℝ) / 2)) (fun k => clamp (((q.1 k : ℝ) + 1) / 3)),
    (continuous_cubeCons n).comp
      (f := fun q : (I^(Fin n)) × I =>
        (clamp ((q.2 : ℝ) / 2), fun k => clamp (((q.1 k : ℝ) + 1) / 3)))
      (by fun_prop)⟩

/-- The box retracts onto the cylinder: `boxRetr ∘ boxIncl = id`. -/
theorem boxRetr_boxIncl (n : ℕ) (q : (I^(Fin n)) × I) : boxRetr n (boxIncl n q) = q := by
  obtain ⟨c, t⟩ := q
  have hc : ∀ k, ((clamp (((c k : ℝ) + 1) / 3) : I) : ℝ) = ((c k : ℝ) + 1) / 3 := fun k => by
    have := (c k).2
    exact coe_clamp_of_mem (by linarith [this.1]) (by linarith [this.2])
  have ht : ((clamp ((t : ℝ) / 2) : I) : ℝ) = (t : ℝ) / 2 := by
    have := t.2
    exact coe_clamp_of_mem (by linarith [this.1]) (by linarith [this.2])
  have hw : ∀ k, sideWeight (((c k : ℝ) + 1) / 3) = 1 := fun k => by
    have := (c k).2
    have hm : 1 / 3 ≤ min (((c k : ℝ) + 1) / 3) (1 - ((c k : ℝ) + 1) / 3) :=
      le_min (by linarith [this.1]) (by linarith [this.2])
    exact min_eq_left (by linarith)
  have hs : topWeight ((t : ℝ) / 2) = 1 := min_eq_left (by linarith [t.2.2])
  refine Prod.ext (funext fun k => ?_) ?_
  · change clamp (3 * ((clamp (((c k : ℝ) + 1) / 3) : I) : ℝ) - 1) = c k
    rw [hc k, show 3 * (((c k : ℝ) + 1) / 3) - 1 = c k by ring, clamp_val]
  · change clamp (2 * ((clamp ((t : ℝ) / 2) : I) : ℝ) * topWeight (clamp ((t : ℝ) / 2) : I) *
      ∏ k : Fin n, sideWeight ((clamp (((c k : ℝ) + 1) / 3) : I) : ℝ)) = t
    simp only [hc, ht, hw, hs, Finset.prod_const_one]
    rw [show 2 * ((t : ℝ) / 2) * 1 * 1 = t by ring, clamp_val]

/-- The retraction sends the boundary of the cube to the bottom face `Iⁿ × {0}`. -/
theorem boxRetr_snd_of_mem (n : ℕ) {x : I^(Fin (n + 1))} (hx : x ∈ Cube.boundary (Fin (n + 1))) :
    (boxRetr n x).2 = 0 := by
  have key : 2 * (x 0 : ℝ) * topWeight (x 0) * ∏ k : Fin n, sideWeight (x k.succ) = 0 := by
    rcases (mem_boundary_succ_iff x).1 hx with (h | h) | ⟨k, hk⟩
    · rw [h]
      simp
    · rw [h]
      norm_num [topWeight]
    · rw [Finset.prod_eq_zero (Finset.mem_univ k)]
      · ring
      · rcases hk with h | h <;> (dsimp only at h; rw [h]; norm_num [sideWeight])
  change clamp (2 * (x 0 : ℝ) * topWeight (x 0) * ∏ k : Fin n, sideWeight (x k.succ)) = 0
  rw [key, clamp_zero]

/-- The bottom face of the box lies on the boundary of the cube. -/
theorem boxIncl_mem (n : ℕ) (c : I^(Fin n)) : boxIncl n (c, 0) ∈ Cube.boundary (Fin (n + 1)) :=
  (mem_boundary_succ_iff _).2 (Or.inl (Or.inl (by
    change clamp (((0 : I) : ℝ) / 2) = 0
    rw [Set.Icc.coe_zero, zero_div, clamp_zero])))

/-- An `I`-injective is a Serre fibration: the homotopy lifting problem on `Iⁿ × I` is moved to
the cube `Iⁿ⁺¹` by `boxRetr`, lifted rel boundary, and moved back by `boxIncl`. -/
theorem isSerreFibration_of_igen_rlp {X Y : DeltaGenerated.{u}} {p : X ⟶ Y}
    (hp : Igen.{u}.rlp p) : IsSerreFibration p.hom.hom := by
  intro n g H hH
  obtain ⟨L, hL, hpL⟩ := exists_lift_rel_boundary hp (n + 1)
    (g.comp (ContinuousMap.fst.comp ((boxRetr n).comp ⟨Subtype.val, continuous_subtype_val⟩)))
    (H.comp (boxRetr n)) (fun b => by
      change H (boxRetr n b) = p.hom.hom (g (boxRetr n b).1)
      rw [← hH]
      exact congrArg H (Prod.ext rfl (boxRetr_snd_of_mem n b.2)))
  refine ⟨L.comp (boxIncl n), fun c => (hL ⟨_, boxIncl_mem n c⟩).trans ?_, ?_⟩
  · change g (boxRetr n (boxIncl n (c, 0))).1 = g c
    rw [boxRetr_boxIncl]
  · ext q
    change (p.hom.hom.comp L) (boxIncl n q) = H q
    rw [hpL]
    change H (boxRetr n (boxIncl n q)) = H q
    rw [boxRetr_boxIncl]

/-- An `I`-injective lifts a homotopy `I × Iⁿ → Y`, fixed on `∂Iⁿ`, from `p ∘ α` to `p ∘ β`, where
`α` and `β` agree on `∂Iⁿ`, to a homotopy from `α` to `β` fixed on `∂Iⁿ`. The boundary datum on
`∂Iⁿ⁺¹` is `α` below the height `1/2` and `β` above it; they meet only where they agree. -/
theorem exists_lift_homotopy {X Y : DeltaGenerated.{u}} {p : X ⟶ Y} (hp : Igen.{u}.rlp p)
    (n : ℕ) (α β : C(I^(Fin n), X)) (hαβ : ∀ c ∈ Cube.boundary (Fin n), α c = β c)
    (H : C(I × I^(Fin n), Y)) (h0 : ∀ c, H (0, c) = p.hom.hom (α c))
    (h1 : ∀ c, H (1, c) = p.hom.hom (β c))
    (hb : ∀ t, ∀ c ∈ Cube.boundary (Fin n), H (t, c) = p.hom.hom (α c)) :
    ∃ G : C(I × I^(Fin n), X), (∀ c, G (0, c) = α c) ∧ (∀ c, G (1, c) = β c) ∧
      (∀ t, ∀ c ∈ Cube.boundary (Fin n), G (t, c) = α c) ∧ p.hom.hom.comp G = H := by
  let tl : C(I^(Fin (n + 1)), I^(Fin n)) := ⟨fun x k => x k.succ, by fun_prop⟩
  let f : C(Cube.boundary (Fin (n + 1)), X) :=
    ⟨fun b => if (b.1 0 : ℝ) ≤ 1 / 2 then α (tl b.1) else β (tl b.1), by
      refine continuous_if_le
        (continuous_subtype_val.comp ((continuous_apply 0).comp continuous_subtype_val))
        continuous_const (by fun_prop) (by fun_prop) ?_
      intro b hb'
      rcases (mem_boundary_succ_iff b.1).1 b.2 with (h | h) | h
      · rw [h] at hb'
        norm_num at hb'
      · rw [h] at hb'
        norm_num at hb'
      · exact hαβ _ h⟩
  have hf : ∀ b : Cube.boundary (Fin (n + 1)), f b =
      if (b.1 0 : ℝ) ≤ 1 / 2 then α (tl b.1) else β (tl b.1) := fun _ => rfl
  obtain ⟨L, hL, hpL⟩ := exists_lift_rel_boundary hp (n + 1) f
    (H.comp ⟨fun x => (x 0, tl x), by fun_prop⟩) (fun b => by
      change H (b.1 0, tl b.1) = p.hom.hom (f b)
      rw [hf]
      rcases (mem_boundary_succ_iff b.1).1 b.2 with (h | h) | h
      · rw [if_pos (by rw [h]; norm_num), h]
        exact h0 _
      · rw [if_neg (by rw [h]; norm_num), h]
        exact h1 _
      · split_ifs
        · exact hb _ _ h
        · exact (hb _ _ h).trans (congrArg p.hom.hom (hαβ _ h)))
  let cons : C(I × I^(Fin n), I^(Fin (n + 1))) := ⟨fun q => cubeCons q.1 q.2, continuous_cubeCons n⟩
  have htl : ∀ t c, tl (cubeCons t c) = c := fun _ _ => rfl
  refine ⟨L.comp cons, fun c => ?_, fun c => ?_, fun t c hc => ?_, ?_⟩
  · refine (hL ⟨cubeCons 0 c, (mem_boundary_succ_iff _).2 (Or.inl (Or.inl rfl))⟩).trans ?_
    rw [hf]
    change (if ((0 : I) : ℝ) ≤ 1 / 2 then α (tl (cubeCons 0 c)) else β (tl (cubeCons 0 c))) = α c
    rw [if_pos (by norm_num), htl]
  · refine (hL ⟨cubeCons 1 c, (mem_boundary_succ_iff _).2 (Or.inl (Or.inr rfl))⟩).trans ?_
    rw [hf]
    change (if ((1 : I) : ℝ) ≤ 1 / 2 then α (tl (cubeCons 1 c)) else β (tl (cubeCons 1 c))) = β c
    rw [if_neg (by norm_num), htl]
  · refine (hL ⟨cubeCons t c, (mem_boundary_succ_iff _).2 (Or.inr hc)⟩).trans ?_
    rw [hf]
    change (if ((t : I) : ℝ) ≤ 1 / 2 then α (tl (cubeCons t c)) else β (tl (cubeCons t c))) = α c
    rw [htl]
    split_ifs
    · rfl
    · exact (hαβ c hc).symm
  · ext q
    change (p.hom.hom.comp L) (cons q) = H q
    rw [hpL]
    rfl

/-- The empty boundary of `I⁰` has no points. -/
instance isEmpty_boundary_zero : IsEmpty (Cube.boundary (Fin 0)) :=
  ⟨fun b => by
    obtain ⟨i, -⟩ := b.2
    exact i.elim0⟩

/-- An `I`-injective is onto (the lift of the cell `∅ → ∗`). -/
theorem surjective_of_igen_rlp {X Y : DeltaGenerated.{u}} {p : X ⟶ Y} (hp : Igen.{u}.rlp p) :
    Function.Surjective p.hom.hom := by
  intro y
  obtain ⟨L, -, hpL⟩ := exists_lift_rel_boundary hp 0
    ⟨fun b => isEmptyElim b, continuous_of_discreteTopology⟩ (ContinuousMap.const _ y)
    (fun b => isEmptyElim b)
  exact ⟨L (fun i => i.elim0), DFunLike.congr_fun hpL _⟩

/-- An `I`-injective is bijective on `π₀`. -/
theorem bijective_pi0Map_of_igen_rlp {X Y : DeltaGenerated.{u}} {p : X ⟶ Y}
    (hp : Igen.{u}.rlp p) : Function.Bijective (pi0Map p.hom.hom) := by
  refine ⟨fun a b hab => ?_, fun b => ?_⟩
  · induction a using ZerothHomotopy.rec with
    | mk x₁ =>
    induction b using ZerothHomotopy.rec with
    | mk x₂ =>
    obtain ⟨γ⟩ : Joined (p.hom.hom x₁) (p.hom.hom x₂) := Quotient.exact hab
    obtain ⟨G, hG0, hG1, -, -⟩ := exists_lift_homotopy hp 0 (ContinuousMap.const _ x₁)
      (ContinuousMap.const _ x₂) (fun c hc => isEmptyElim (⟨c, hc⟩ : Cube.boundary (Fin 0)))
      (γ.toContinuousMap.comp ContinuousMap.fst) (fun _ => γ.source) (fun _ => γ.target)
      (fun _ c hc => isEmptyElim (⟨c, hc⟩ : Cube.boundary (Fin 0)))
    let c0 : I^(Fin 0) := fun i => i.elim0
    exact ZerothHomotopy.sound
      { toFun := fun t => G (t, c0)
        continuous_toFun := by fun_prop
        source' := hG0 c0
        target' := hG1 c0 }
  · induction b using ZerothHomotopy.rec with
    | mk y =>
    obtain ⟨x, hx⟩ := surjective_of_igen_rlp hp y
    exact ⟨ZerothHomotopy.mk x, by rw [pi0Map_mk, hx]⟩

/-- An `I`-injective is bijective on `πₙ` at every basepoint. -/
theorem bijective_piMap_of_igen_rlp {X Y : DeltaGenerated.{u}} {p : X ⟶ Y}
    (hp : Igen.{u}.rlp p) (n : ℕ) (x : X) :
    Function.Bijective (piMap p.hom.hom (x := x) rfl n) := by
  refine ⟨fun a b hab => ?_, fun b => ?_⟩
  · induction a using Quotient.inductionOn' with
    | h a =>
    induction b using Quotient.inductionOn' with
    | h b =>
    obtain ⟨H⟩ : (p.hom.hom.comp a.1).HomotopicRel (p.hom.hom.comp b.1) (Cube.boundary (Fin n)) :=
      Quotient.exact' hab
    obtain ⟨G, hG0, hG1, hGb, -⟩ := exists_lift_homotopy hp n a.1 b.1
      (fun c hc => (a.2 c hc).trans (b.2 c hc).symm) H.toContinuousMap
      (fun c => H.apply_zero c) (fun c => H.apply_one c) (fun t c hc => H.eq_fst t hc)
    exact Quotient.sound ⟨
      { toFun := G
        map_zero_left := hG0
        map_one_left := hG1
        prop' := fun t c hc => hGb t c hc }⟩
  · induction b using Quotient.inductionOn' with
    | h b =>
    obtain ⟨L, hL, hpL⟩ := exists_lift_rel_boundary hp n (ContinuousMap.const _ x) b.1
      (fun c => b.2 c.1 c.2)
    refine ⟨Quotient.mk' ⟨L, fun c hc => hL ⟨c, hc⟩⟩, ?_⟩
    rw [piMap_mk]
    exact congrArg Quotient.mk' (Subtype.ext hpL)

/-- Module-free: an `I`-injective is a Serre fibration, bijective on `π₀` and on every
`πₙ` at every basepoint. -/
theorem igen_rlp_serre_and_bijective {X Y : DeltaGenerated.{u}} {p : X ⟶ Y}
    (hp : Igen.{u}.rlp p) :
    IsSerreFibration p.hom.hom ∧ Function.Bijective (pi0Map p.hom.hom) ∧
      ∀ (n : ℕ) (x : X), Function.Bijective (piMap p.hom.hom (x := x) rfl n) :=
  ⟨isSerreFibration_of_igen_rlp hp, bijective_pi0Map_of_igen_rlp hp,
    bijective_piMap_of_igen_rlp hp⟩

end DeltaGeneratedQuillen
