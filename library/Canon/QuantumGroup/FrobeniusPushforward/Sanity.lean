/-
Tests for the functor of invariants of the small quantum group.
-/
import Canon.QuantumGroup.FrobeniusAdjunction
import Canon.Lemmas.QuantumGroup.FrobeniusTorusExample
import Canon.Lemmas.QuantumGroup.FrobeniusWeylExample

/-!
# Tests for `QuantumGroup.ReductiveDatum.frobeniusPushforward`

* Every `G`: the vectors are those that the `E_i`, `F_i` kill and the `K_μ` fix; `e_i`, `f_i`
  act as `E_i^(ℓ)`, `F_i^(ℓ)`; weight `y` is degree `ℓ y`; the maps are restricted.
* `Fr_*` is right adjoint to `Fr^*`, with `Fr_* Fr^*` the identity, and lax monoidal by inclusions.
* `GL₁` at a cube root of unity: the invariants of the object of degree `1` vanish and those of
  degree `3` have weight `1`.
* `SL₂`: a Weyl module that goes to the defining module.
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct

namespace QuantumGroup.FrobeniusPushforwardSanity

open ReductiveDatum ReductiveDatum.envelopingAlgebra

section General

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} (hq : G.IsFrobeniusOrder q)

/-- The vector of `W` that underlies a vector of `Fr_* W`. -/
def incl (W : LocallyFiniteLusztigRep G ℂ q) :
    ((frobeniusPushforward hq).obj W).V →ₗ[ℂ] W.obj.V :=
  W.obj.smallInvariants.subtype

/-- `Fr_* W` embeds in `W`. -/
theorem incl_injective (W : LocallyFiniteLusztigRep G ℂ q) : Function.Injective (incl hq W) :=
  Subtype.val_injective

/-- The vectors of `Fr_* W` are those that the `E_i` and `F_i` kill and the `K_μ` fix. -/
theorem mem_range_incl_iff (W : LocallyFiniteLusztigRep G ℂ q) (w : W.obj.V) :
    (∃ u, incl hq W u = w) ↔
      (∀ i, W.obj.ρ (RestrictedUq.E G.latticeDatum ℂ q i 1) w = 0) ∧
      (∀ i, W.obj.ρ (RestrictedUq.F G.latticeDatum ℂ q i 1) w = 0) ∧
      ∀ μ, W.obj.ρ (RestrictedUq.K G.latticeDatum ℂ q μ) w = w := by
  rw [← LusztigRep.mem_smallInvariants]
  exact ⟨fun ⟨u, hu⟩ => hu ▸ u.2, fun h => ⟨⟨w, h⟩, rfl⟩⟩

/-- `e_i` acts on `Fr_* W` as `E_i^(ℓ)` does on `W`. -/
theorem pushforward_e (W : LocallyFiniteLusztigRep G ℂ q) (i : I)
    (u : ((frobeniusPushforward hq).obj W).V) :
    incl hq W (((frobeniusPushforward hq).obj W).ρ (ι G ℂ (lieAlgebra.e G ℂ i)) u) =
      W.obj.ρ (RestrictedUq.E G.latticeDatum ℂ q i (orderOf q)) (incl hq W u) := by
  change W.obj.smallInvariants.subtype
    (LusztigRep.invariantsAction hq W.property (ι G ℂ (lieAlgebra.e G ℂ i)) u) = _
  rw [LusztigRep.invariantsAction_e]
  rfl

/-- `f_i` acts on `Fr_* W` as `F_i^(ℓ)` does on `W`. -/
theorem pushforward_f (W : LocallyFiniteLusztigRep G ℂ q) (i : I)
    (u : ((frobeniusPushforward hq).obj W).V) :
    incl hq W (((frobeniusPushforward hq).obj W).ρ (ι G ℂ (lieAlgebra.f G ℂ i)) u) =
      W.obj.ρ (RestrictedUq.F G.latticeDatum ℂ q i (orderOf q)) (incl hq W u) := by
  change W.obj.smallInvariants.subtype
    (LusztigRep.invariantsAction hq W.property (ι G ℂ (lieAlgebra.f G ℂ i)) u) = _
  rw [LusztigRep.invariantsAction_f]
  rfl

/-- A vector of `Fr_* W` has weight `y` exactly when it has degree `ℓ y` in `W`. -/
theorem pushforward_weight (W : LocallyFiniteLusztigRep G ℂ q) (y : Λ)
    (u : ((frobeniusPushforward hq).obj W).V) :
    u ∈ ((frobeniusPushforward hq).obj W).weight y ↔
      incl hq W u ∈ W.obj.weight (orderOf q • y) :=
  ⟨LusztigRep.mem_weight_of_mem_weightSpace hq W.property,
    LusztigRep.mem_weightSpace_of_mem_weight hq W.property⟩

/-- `Fr_*` restricts the maps. -/
theorem pushforward_map {W W' : LocallyFiniteLusztigRep G ℂ q} (g : W ⟶ W')
    (u : ((frobeniusPushforward hq).obj W).V) :
    incl hq W' (((frobeniusPushforward hq).map g).1 u) = g.hom.1 (incl hq W u) :=
  rfl

/-- The inclusions `W^u ⊗ W'^u → (W ⊗ W')^u` are maps of `G`-modules. -/
theorem exists_tensor_hom (W W' : LocallyFiniteLusztigRep G ℂ q) :
    ∃ m : (frobeniusPushforward hq).obj W ⊗ (frobeniusPushforward hq).obj W' ⟶
        (frobeniusPushforward hq).obj (W ⊗ W'),
      ∀ u u', incl hq (W ⊗ W') (m.1 (u ⊗ₜ[ℂ] u')) = incl hq W u ⊗ₜ[ℂ] incl hq W' u' :=
  letI := (pullbackPushforwardAdjunction hq).rightAdjointLaxMonoidal
  ⟨Functor.LaxMonoidal.μ (frobeniusPushforward hq) W W', frobeniusPushforward_μ_tmul hq W W'⟩

/-- `Fr_*` is right adjoint to `Fr^*`, and `Fr_* Fr^*` is the identity. -/
theorem nonempty_adjunction :
    Nonempty (frobeniusPullback hq ⊣ frobeniusPushforward hq) ∧
      Nonempty (frobeniusPullback hq ⋙ frobeniusPushforward hq ≅ 𝟭 (ClassicalRep G ℂ)) :=
  ⟨⟨pullbackPushforwardAdjunction hq⟩, ⟨pullbackPushforwardIso hq⟩⟩

end General

/-! ### `GL₁` -/

open FrobeniusExample

/-- A coweight pairs the weight `3` into the multiples of `ℓ`. -/
theorem zeta_zpow_three (μ : ℤ →+ ℤ) : ((zeta ^ μ 3 : ℂˣ) : ℂ) = 1 := by
  rw [show (3 : ℤ) = orderOf zeta • (1 : ℤ) by rw [orderOf_zeta]; norm_num, map_nsmul,
    nsmul_eq_mul, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, Units.val_one]

/-- The invariants of the object of degree `1` vanish. -/
theorem gl1_pushforward_line_one
    (u : ((frobeniusPushforward (G := torus ℤ) isFrobeniusOrder_zeta).obj (line 1)).V) :
    incl isFrobeniusOrder_zeta (line 1) u = (0 : ℂ) :=
  eq_zero_of_mem_smallInvariants_line (x := 1) (by norm_num)
    (Subtype.prop (u : (line 1).obj.smallInvariants))

/-- The invariants of the object of degree `3` have a nonzero vector of weight `1`. -/
theorem gl1_pushforward_line_three :
    ∃ u : ((frobeniusPushforward (G := torus ℤ) isFrobeniusOrder_zeta).obj (line 3)).V,
      u ≠ 0 ∧ u ∈ ((frobeniusPushforward (G := torus ℤ) isFrobeniusOrder_zeta).obj
        (line 3)).weight (1 : ℤ) := by
  obtain ⟨u, hu⟩ := (mem_range_incl_iff isFrobeniusOrder_zeta (line 3) (1 : ℂ)).2
    ⟨fun i => i.elim0, fun i => i.elim0, fun μ => by
      refine ((line 3).obj.K_apply μ 3 _ (line_mem_weight 3 _)).trans ?_
      rw [zeta_zpow_three]
      exact one_smul ℂ _⟩
  refine ⟨u, fun h => one_ne_zero (α := ℂ) ?_,
    (pushforward_weight isFrobeniusOrder_zeta (line 3) 1 u).2 ?_⟩
  · exact hu.symm.trans ((congrArg (incl isFrobeniusOrder_zeta (line 3)) h).trans (map_zero _))
  · rw [hu, orderOf_zeta]
    simpa using line_mem_weight 3 (1 : ℂ)

/-! ### `SL₂` -/

open FrobeniusWeylExample

/-- At a root of unity of odd order `ℓ > 1` the Weyl module of highest weight `3 ℓ - 2` goes to the
defining module of `SL₂`. -/
theorem sl2_pushforward_weyl {p : ℂˣ} (hp : sl2.IsFrobeniusOrder p) {n : ℕ}
    (hn : n + 2 = 3 * orderOf p) :
    ∃ b : Module.Basis (Fin 2) ℂ ((frobeniusPushforward hp).obj (weyl p n)).V,
      let e := ((frobeniusPushforward hp).obj (weyl p n)).ρ (ι sl2 ℂ (lieAlgebra.e sl2 ℂ 0))
      let f := ((frobeniusPushforward hp).obj (weyl p n)).ρ (ι sl2 ℂ (lieAlgebra.f sl2 ℂ 0))
      (e (b 0) = 0 ∧ e (b 1) = b 0) ∧ f (b 0) = b 1 ∧ f (b 1) = 0 := by
  have hl := hp.one_lt
  let j : Fin (n + 1) := ⟨orderOf p - 1, by omega⟩
  let k : Fin (n + 1) := ⟨2 * orderOf p - 1, by omega⟩
  have hjk : j ≠ k := fun h => by have := congrArg Fin.val h; simp only [j, k] at this; omega
  have hS (v : Fin (n + 1) → ℂ) : v ∈ (LusztigRep.weyl sl2 ℂ p n n rfl).smallInvariants ↔
      ∀ i, i ≠ j → i ≠ k → v i = 0 :=
    (mem_smallInvariants_weyl_iff hp hn v).trans (forall_congr' fun i => by
      simp only [ne_eq, Fin.ext_iff, j, k]
      exact imp_congr (not_congr (by omega)) (imp_congr_left (not_congr (by omega))))
  let b : Fin 2 → (LusztigRep.weyl sl2 ℂ p n n rfl).smallInvariants :=
    ![⟨Pi.single j 1, (hS _).2 fun i h _ => Pi.single_eq_of_ne h _⟩,
      ⟨Pi.single k 1, (hS _).2 fun i _ h => Pi.single_eq_of_ne h _⟩]
  have hb : LinearIndependent ℂ b := LinearIndependent.pair_iff.2 fun s t h => by
    have h' (i : Fin (n + 1)) : s * (Pi.single j 1 : Fin (n + 1) → ℂ) i +
      t * (Pi.single k 1 : Fin (n + 1) → ℂ) i = 0 := congrFun (congrArg Subtype.val h) i
    exact ⟨by simpa [hjk] using h' j, by simpa [hjk.symm] using h' k⟩
  have hb' : ⊤ ≤ Submodule.span ℂ (Set.range b) := fun v _ => by
    rw [Matrix.range_cons_cons_empty, Submodule.mem_span_pair]
    refine ⟨v.1 j, v.1 k, Subtype.ext (funext fun i => ?_)⟩
    change v.1 j * (Pi.single j 1 : Fin (n + 1) → ℂ) i +
      v.1 k * (Pi.single k 1 : Fin (n + 1) → ℂ) i = v.1 i
    by_cases hj : i = j
    · simp [hj, hjk]
    · by_cases hk : i = k
      · simp [hk, hjk.symm]
      · simp [hj, hk, (hS v.1).1 v.2 i hj hk]
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := weyl_E_F_single hp hn (j := j) (k := k)
    (by simp only [j]; omega) (by simp only [k]; omega)
  obtain ⟨B, hB⟩ : ∃ B : Module.Basis (Fin 2) ℂ ((frobeniusPushforward hp).obj (weyl p n)).V,
    ∀ i, B i = b i := ⟨.mk hb hb', fun i => Module.Basis.mk_apply hb hb' i⟩
  refine ⟨B, ?_⟩
  rw [hB, hB]
  exact ⟨⟨Subtype.ext ((pushforward_e hp (weyl p n) 0 (b 0)).trans h2),
    Subtype.ext ((pushforward_e hp (weyl p n) 0 (b 1)).trans h1)⟩,
    Subtype.ext ((pushforward_f hp (weyl p n) 0 (b 0)).trans h3),
    Subtype.ext ((pushforward_f hp (weyl p n) 0 (b 1)).trans h4)⟩

end QuantumGroup.FrobeniusPushforwardSanity

end
