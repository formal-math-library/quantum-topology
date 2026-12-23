/-
Tests for the monoidal structures on topologically free modules of a Lie algebra.
-/
import Canon.DrinfeldCategory.Associator
import Canon.DrinfeldCategory.Braiding.Sanity
import Canon.Published2.DrinfeldCategory.Monoidal

/-!
# Tests for the monoidal structures on topologically free modules

The morphisms of topologically free modules are those of the library's category, and a linear map
that does not commute with the Lie algebra is none.  The category with the usual associativity
constraint is the one of the series `1`, and the flip makes it symmetric.  The trivial pair and the
pair of every Drinfeld associator are quasitriangular; a scalar other than `1` is no `R`.
-/

namespace Published2.DrinfeldCategory.MonoidalSanity

universe u

open CategoryTheory TopologicallyFreeLieModule UniversalEnvelopingAlgebra
open scoped TensorProduct

attribute [local instance] LieRing.ofAssociativeRing

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]

/-! ### Morphisms -/

private theorem toEnd_eq (X : TopologicallyFreeLieModule k g) (x : g) :
    X.toEnd x = FormalHom.Series.ofHom (FormalHom.ofSeries (X.ρ x)) := by
  rw [← FormalHom.Series.endEquiv_apply, ρ_apply, RingEquiv.apply_symm_apply]

private theorem ofHom_mem_moduleHom_iff {X Y : TopologicallyFreeLieModule k g}
    (f : ℕ → (X.V →ₗ[k] Y.V)) :
    FormalHom.Series.ofHom f ∈ moduleHom X Y ↔ IsEquivariant X Y f :=
  forall_congr' fun x => by
    rw [toEnd_eq, toEnd_eq, ← FormalHom.Series.ofHom_comp, ← FormalHom.Series.ofHom_comp,
      FormalHom.Series.ofHom_injective.eq_iff]

/-- The morphisms are those of the category of topologically free modules, with the usual
composition: a morphism `∑ fₙ ℏⁿ` of the category is the `k[[ℏ]]`-linear map that sends `v` in `V`
to `∑ fₙ(v) ℏⁿ`. -/
theorem exists_equiv_hom : ∃ e : ∀ X Y : TopologicallyFreeLieModule k g, (X ⟶ Y) ≃ moduleHom X Y,
    (∀ X Y (f : X ⟶ Y) (v : FormalHom.Series X.V),
      ((e X Y f).1 v).coeff = FormalHom.applySeries f.1 v.coeff) ∧
    (∀ X, (e X X (𝟙 X)).1 = LinearMap.id) ∧
    ∀ X Y Z (f : X ⟶ Y) (f' : Y ⟶ Z), (e X Z (f ≫ f')).1 = (e Y Z f').1 ∘ₗ (e X Y f).1 := by
  refine ⟨fun X Y => Equiv.ofBijective
    (fun f => ⟨FormalHom.Series.ofHom f.1, (ofHom_mem_moduleHom_iff f.1).2 f.2⟩)
    ⟨fun f f' h => Subtype.ext (FormalHom.Series.ofHom_injective (congrArg Subtype.val h)),
      fun F => ?_⟩, fun X Y f v => rfl, fun X => FormalHom.Series.ofHom_const_id,
    fun X Y Z f f' => FormalHom.Series.ofHom_comp f'.1 f.1⟩
  obtain ⟨a, ha⟩ := FormalHom.Series.ofHom_surjective F.1
  exact ⟨⟨a, (ofHom_mem_moduleHom_iff a).1 (ha ▸ F.2)⟩, Subtype.ext ha⟩

/-- On the column vectors with the action of all matrices, the only endomorphisms are the
multiplications by the power series `c` in `ℚ[[ℏ]]`. -/
theorem mem_moduleHom_columnModule_iff {n : Type} [Fintype n] [DecidableEq n]
    (F : FormalHom.Series (n → ℚ) →ₗ[PowerSeries ℚ] FormalHom.Series (n → ℚ)) :
    F ∈ moduleHom (columnModule n) (columnModule n) ↔
      ∃ c : PowerSeries ℚ, F = c • LinearMap.id := by
  refine ⟨fun hF => ?_, fun ⟨c, hc⟩ => ?_⟩
  · obtain ⟨a, rfl⟩ := FormalHom.Series.ofHom_surjective F
    have h (N : ℕ) (A : Matrix n n ℚ) : a N ∘ₗ Matrix.toLin' A = Matrix.toLin' A ∘ₗ a N := by
      have e : FormalHom.ofSeries ((columnModule n).ρ A) = FormalHom.const (Matrix.toLin' A) :=
        funext fun m => (congrArg (fun s => PowerSeries.coeff m s) (columnModule_ρ A)).trans
          ((PowerSeries.coeff_C m _).trans (by cases m <;> rfl))
      have h₁ : FormalHom.comp a (FormalHom.const (Matrix.toLin' A)) =
          FormalHom.comp (FormalHom.const (Matrix.toLin' A)) a := by
        rw [← e]
        exact (ofHom_mem_moduleHom_iff (X := columnModule n) (Y := columnModule n) a).1 hF A
      rw [FormalHom.comp_const, FormalHom.const_comp] at h₁
      exact congrFun h₁ N
    have hs (N : ℕ) : ∃ c : ℚ, a N = c • LinearMap.id := by
      obtain ⟨c, hc⟩ := Matrix.mem_range_scalar_iff_commute_single'.2 fun i j =>
        (show Commute (Matrix.single i j 1) (LinearMap.toMatrix' (a N)) from by
          apply Matrix.toLin'.injective
          rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix', h])
      refine ⟨c, LinearMap.toMatrix'.injective ?_⟩
      rw [← hc, map_smul, LinearMap.toMatrix'_id]
      exact Matrix.smul_one_eq_diagonal c |>.symm
    choose c hc using hs
    have ha : a = FormalHom.scalar (n → ℚ) (PowerSeries.mk c) := funext fun N => by
      rw [hc, FormalHom.scalar, PowerSeries.coeff_mk]
    refine ⟨PowerSeries.mk c, LinearMap.ext fun v => FormalHom.Series.ext ?_⟩
    rw [FormalHom.Series.coeff_ofHom, ha, LinearMap.smul_apply, FormalHom.Series.coeff_smul,
      LinearMap.id_apply]
  · exact hc ▸ (moduleHom (columnModule n) (columnModule n)).smul_mem c fun x => rfl

/-! ### The usual associativity constraint -/

/-- The associativity constraint sends `(u ⊗ v) ⊗ w` to `u ⊗ (v ⊗ w)`. -/
theorem associator_hom_val (X Y Z : TopologicallyFreeLieModule k g) (u : X.V) (v : Y.V) (w : Z.V)
    (n : ℕ) :
    ((monoidal k g).associator X Y Z).hom.1 n ((u ⊗ₜ[k] v) ⊗ₜ[k] w) =
      if n = 0 then u ⊗ₜ[k] (v ⊗ₜ[k] w) else 0 := by
  refine (LinearMap.congr_fun (congrFun (assocSeries_one X Y Z) n) _).trans ?_
  cases n
  · exact TensorProduct.assoc_tmul u v w
  · rfl

/-- The category is the one of the series `1`. -/
theorem isDrinfeldMonoidal_monoidal : IsDrinfeldMonoidal k g 1 (monoidal k g) :=
  ⟨coeff_one_mem_invariants, _, _, isUnit_one, rfl⟩

/-- The flip makes the category with the usual associativity constraint symmetric. -/
theorem exists_symmetricCategory : ∃ S : @SymmetricCategory (TopologicallyFreeLieModule k g) _
    (monoidal k g), ∀ X Y, @BraidedCategory.braiding _ _ (monoidal k g) S.toBraidedCategory X Y =
      flipIso X Y :=
  letI := monoidal k g
  ⟨{  braiding := flipIso
      braiding_naturality_right := fun X {Y Z} f => Subtype.ext (FormalHom.comm_lTensor f.1)
      braiding_naturality_left := fun {X Y} f Z => Subtype.ext (FormalHom.comm_rTensor f.1)
      hexagon_forward := fun X Y Z => Subtype.ext <| by
        change FormalHom.comp (FormalHom.comp (assocSeries 1 Y Z X)
            (FormalHom.const (TensorProduct.comm k X.V (Y.V ⊗[k] Z.V)).toLinearMap))
            (assocSeries 1 X Y Z) =
          FormalHom.comp (FormalHom.comp
            (FormalHom.lTensor Y.V (FormalHom.const (TensorProduct.comm k X.V Z.V).toLinearMap))
            (assocSeries 1 Y X Z))
            (FormalHom.rTensor Z.V (FormalHom.const (TensorProduct.comm k X.V Y.V).toLinearMap))
        rw [assocSeries_one, assocSeries_one, assocSeries_one]
        exact FormalHom.hexagon_forward_const
      hexagon_reverse := fun X Y Z => Subtype.ext <| by
        change FormalHom.comp (FormalHom.comp (assocInvSeries 1 Z X Y)
            (FormalHom.const (TensorProduct.comm k (X.V ⊗[k] Y.V) Z.V).toLinearMap))
            (assocInvSeries 1 X Y Z) =
          FormalHom.comp (FormalHom.comp
            (FormalHom.rTensor Y.V (FormalHom.const (TensorProduct.comm k X.V Z.V).toLinearMap))
            (assocInvSeries 1 X Z Y))
            (FormalHom.lTensor X.V (FormalHom.const (TensorProduct.comm k Y.V Z.V).toLinearMap))
        rw [assocInvSeries_one, assocInvSeries_one, assocInvSeries_one]
        exact FormalHom.hexagon_reverse_const
      symmetry := fun X Y => (flipIso X Y).hom_inv_id }, fun _ _ => rfl⟩

/-! ### Quasitriangular pairs -/

private theorem coeff_algebraMap_mem_invariants {n : ℕ} (c : k) (i : ℕ) :
    PowerSeries.coeff i (algebraMap k
      (PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g)) c) ∈ invariants k g n := by
  rw [PowerSeries.algebraMap_apply, PowerSeries.coeff_C]
  split_ifs
  · exact Subalgebra.algebraMap_mem _ _
  · exact Subalgebra.zero_mem _

private theorem pairIso_one (X Y : TopologicallyFreeLieModule k g)
    (h : ∀ i, PowerSeries.coeff i
      ((1 : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
        PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) ∈ invariants k g 2) :
    pairIso X Y 1 h = Iso.refl (tensorObj X Y) := by
  refine Iso.ext (Subtype.ext ?_)
  change FormalHom.ofSeries (PowerSeries.extend (act₂ X Y).toRingHom 1) = _
  rw [map_one, FormalHom.ofSeries_one]
  rfl

/-- The trivial pair is quasitriangular. -/
theorem isQuasitriangular_one : IsQuasitriangular k g 1 1 := by
  obtain ⟨S, hS⟩ := exists_symmetricCategory (k := k) (g := g)
  refine ⟨fun i => by simpa using coeff_algebraMap_mem_invariants (g := g) (n := 2) (1 : k) i,
    monoidal k g, S.toBraidedCategory, isDrinfeldMonoidal_monoidal, fun X Y => heq_of_eq ?_⟩
  rw [hS, pairIso_one]
  exact (Iso.refl_trans _).symm

/-- The series `Φ` of a quasitriangular pair is invertible. -/
theorem isUnit_of_isQuasitriangular
    {Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}
    {R : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ}
    (h : IsQuasitriangular k g Φ R) : IsUnit Φ := by
  obtain ⟨-, M, B, hM, -⟩ := h
  exact hM.constraints.1

/-- A Drinfeld associator `Φ` of a Lie algebra with a symmetric invariant tensor `t` and the
series `exp(ℏ t / 2)` form a quasitriangular pair. -/
theorem isQuasitriangular_of_isDrinfeldAssociator [Algebra ℚ k] {t : g ⊗[k] g}
    {Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}
    (h : LieAlgebra.IsDrinfeldAssociator k g t Φ) :
    IsQuasitriangular k g Φ
      ⟨expHalf k g t, expHalf k g (-t), expHalf_mul_neg k g t, expHalf_neg_mul k g t⟩ := by
  refine ⟨coeff_expHalf_mem_invariants k g h.symmInvariant.2, ?_⟩
  obtain ⟨M, B, hM, hB⟩ := h.braided
  refine ⟨M, B, hM, fun X Y => ?_⟩
  obtain ⟨_, _, _, _, rfl⟩ := hM
  refine heq_of_eq (Iso.ext ((eq_of_heq (hB X Y)).trans (Subtype.ext ?_)))
  change FormalHom.comp _ (FormalHom.ofSeries (actSeries₂ X Y (expHalf k g (braidTensor t)))) =
    FormalHom.comp (FormalHom.const _) (FormalHom.ofSeries (actSeries₂ X Y (expHalf k g t)))
  rw [show braidTensor t = t from if_pos h.symmInvariant.2]

private theorem comp_val_zero {X Y Z : TopologicallyFreeLieModule k g} (f : X ⟶ Y) (f' : Y ⟶ Z) :
    (f ≫ f').1 0 = f'.1 0 ∘ₗ f.1 0 := by
  change FormalHom.comp f'.1 f.1 0 = _
  rw [FormalHom.comp_apply, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]

private theorem scalar_braiding_val_zero (X Y : TopologicallyFreeLieModule k g) (c : kˣ)
    (h : ∀ i, PowerSeries.coeff i ((Units.map (algebraMap k (PowerSeries
        (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))).toMonoidHom c : (PowerSeries _)ˣ) :
      PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) ∈ invariants k g 2) :
    (pairIso X Y (Units.map (algebraMap k (PowerSeries
        (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))).toMonoidHom c) h ≪≫
      flipIso X Y).hom.1 0 = (c : k) • (TensorProduct.comm k X.V Y.V).toLinearMap := by
  refine (comp_val_zero _ _).trans ?_
  have e : PowerSeries.coeff 0 (PowerSeries.extend (act₂ X Y).toRingHom
      (algebraMap k (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) c)) =
        (c : k) • LinearMap.id := by
    rw [PowerSeries.algebraMap_apply, ← PowerSeries.map_C, PowerSeries.extend_map_algebraMap,
      PowerSeries.map_C, PowerSeries.coeff_zero_C]
    rfl
  exact (congrArg (fun f => (TensorProduct.comm k X.V Y.V).toLinearMap ∘ₗ f) e).trans
    (LinearMap.comp_smul _ _ _)

/-- An invertible scalar `c` is the `R` of the trivial associator only when it is `1`: the braiding
of the unit with a tensor product would be the multiplication by `c` and by `c²`. -/
theorem isQuasitriangular_scalar_iff (c : kˣ) :
    IsQuasitriangular k g 1 (Units.map (algebraMap k
      (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))).toMonoidHom c) ↔ c = 1 := by
  refine ⟨fun ⟨h, M, B, hM, hB⟩ => ?_, fun h => ?_⟩
  · obtain ⟨_, _, _, _, rfl⟩ := hM
    let U := unit k g
    have H := @BraidedCategory.hexagon_forward _ _ _ B U U U
    have e (X Y : TopologicallyFreeLieModule k g) := eq_of_heq (hB X Y)
    rw [e, e] at H
    have a : (associator 1 U U U).hom.1 0 = (TensorProduct.assoc k k k k).toLinearMap :=
      congrFun (assocSeries_one U U U) 0
    have H₁ : (TensorProduct.assoc k k k k).toLinearMap ∘ₗ
          (((c : k) • (TensorProduct.comm k k (k ⊗[k] k)).toLinearMap) ∘ₗ
            (TensorProduct.assoc k k k k).toLinearMap) =
        ((c : k) • (TensorProduct.comm k k k).toLinearMap).lTensor k ∘ₗ
          ((TensorProduct.assoc k k k k).toLinearMap ∘ₗ
            ((c : k) • (TensorProduct.comm k k k).toLinearMap).rTensor k) := by
      have H₀ := congrArg (fun f => f.1 0) H
      rw [comp_val_zero, comp_val_zero, comp_val_zero, comp_val_zero] at H₀
      have b := scalar_braiding_val_zero U U c h
      have b' := scalar_braiding_val_zero U (tensorObj U U) c h
      refine Eq.trans ?_ (H₀.trans ?_)
      · exact (congrArg₂ (fun (f : (k ⊗[k] k) ⊗[k] k →ₗ[k] k ⊗[k] (k ⊗[k] k))
          (f' : k ⊗[k] (k ⊗[k] k) →ₗ[k] (k ⊗[k] k) ⊗[k] k) => f ∘ₗ (f' ∘ₗ f)) a b').symm
      · exact congrArg₂ (fun (f : (k ⊗[k] k) ⊗[k] k →ₗ[k] k ⊗[k] (k ⊗[k] k))
          (f' : k ⊗[k] k →ₗ[k] k ⊗[k] k) => f'.lTensor k ∘ₗ (f ∘ₗ f'.rTensor k)) a b
    have H₂ : (c : k) = c * c := by
      simpa using congrArg (fun z => TensorProduct.lid k k (TensorProduct.lid k (k ⊗[k] k) z))
        (LinearMap.congr_fun H₁ (((1 : k) ⊗ₜ[k] (1 : k)) ⊗ₜ[k] (1 : k)))
    exact mul_eq_left.1 (Units.ext H₂.symm)
  · rw [h, map_one]
    exact isQuasitriangular_one

end Published2.DrinfeldCategory.MonoidalSanity
