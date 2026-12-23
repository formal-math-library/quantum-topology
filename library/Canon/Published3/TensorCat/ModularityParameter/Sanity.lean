/-
Tests of the modularity parameter.
-/
import Canon.Lemmas.Links3.TensorCat.ToricModular
import Canon.Lemmas.Links3.TensorCat.UnrolledModular
import Canon.Published2.UnrolledSl2.ModifiedTrace.Sanity
import Canon.Published3.TensorCat.ModularityParameter
import Canon.RelativeModular.SurgeryInvariant.Sanity

/-!
# The modularity parameter, tested

* Every relative modular category has a modularity parameter, and only one as soon as it has a
  simple object of a degree outside `X`.
* For the weight modules of the unrolled quantum group of `sl(2)` at `q = exp (π i / r)`, with `r ≥
  2` not divisible by `4`, it is `r ^ 2 r'`, where `r' = r` for odd `r` and `r' = r / 2` for even
  `r`.
* For the toric code, a modular category with four simple objects of dimension `1`, it is `4`; it is
  multiplied by `c ^ 2` when the dimensions are multiplied by `c`.
* The toric code has none when simple objects are left out of the representatives, and the symmetric
  category of `ℤ/2`-graded vector spaces has none.
-/

namespace Published3.ModularityParameterSanity

open CategoryTheory MonoidalCategory QuantumGroup.UnrolledSl2 RelativeModular TensorCat Published2
open TensorCat.Pointed PointedCircles

section General

variable {k : Type*} [Field k] {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {G Z : Type*} [AddCommGroup G] [AddCommGroup Z] {θ : 𝟭 C ≅ 𝟭 C} {𝒞 : G → ObjectProperty C}
  {X : Set G} {σ : Z → C} {A : ObjectProperty C}
  {t : ∀ P : A.FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k} {S : G → Finset C} {ζ ζ' : k}

/-- Property. A relative modular category has a modularity parameter. -/
theorem exists_isModularityParameter (h : IsRelativeModular θ 𝒞 X σ A t S) :
    ∃ ζ : k, IsModularityParameter θ 𝒞 X σ A t S ζ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, ζ, hζ, hmod⟩ := id h
  exact ⟨ζ, h, hζ, fun a ha b hb V hV => (hmod a b ha hb V hV).2⟩

/-- Property. The modularity parameter is determined as soon as there is a simple object of a degree
outside `X`. -/
theorem eq_of_isSimple (h : IsModularityParameter θ 𝒞 X σ A t S ζ)
    (h' : IsModularityParameter θ 𝒞 X σ A t S ζ') {g : G} (hg : g ∉ X) {V : C} (hV : 𝒞 g V)
    (hs : ModifiedTrace.IsSimple k V) : ζ = ζ' := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hrep, _, -, hmod⟩ := h.1
  obtain ⟨U, ⟨hU, -⟩, -⟩ := (hrep g hg).2 V hV hs
  have hU0 : 𝟙 U ≠ 0 := fun h0 =>
    one_ne_zero (((hrep g hg).1 U hU).2.1 (by simp [h0]) : (1 : k) = 0)
  have hd := (hmod g g hg hg U hU).1
  have h3 : (ζ / modifiedDim A t U - ζ' / modifiedDim A t U) •
      (ModifiedTrace.twistedEvaluation θ U ≫ η_ U Uᘁ) = 0 := by
    rw [sub_smul, ← (h.2.2 g hg g hg U hU).1, ← (h'.2.2 g hg g hg U hU).1, sub_self]
  rcases smul_eq_zero.1 h3 with h4 | h4
  · field_simp at h4
    linear_combination h4
  · exact absurd h4 (ModifiedTrace.twistedEvaluation_comp_coevaluation_ne_zero θ hU0)

end General

section Unrolled

variable {r : ℕ} [NeZero r]

/-- Value, the unrolled quantum group of `sl(2)`. For the weight modules at `q = exp (π i / r)`,
with the modified trace on the projective modules and the representatives `V_(s(g) + 2 l)`, `l <
r'`, of the simple modules of a degree `g` up to tensoring with the modules `σ ^ z`, the modularity
parameter is `r ^ 2 r'`. -/
theorem isModularityParameter_weightModule (hr : 2 ≤ r) (h4 : ¬ 4 ∣ r)
    {s : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) → ℂ}
    (hs : ∀ g, ((s g + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = g) (ζ : ℂ) :
    IsModularityParameter (WeightModuleB.twist r) (WeightModuleB.hasDegree r)
        (Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) (sigmaModule r)
        (isProjective (WeightModuleB r)) (UnrolledSl2.modifiedTrace r)
        (fun g => UnrolledModular.typicalSet r (s g)) ζ ↔
      ζ = (r : ℂ) ^ 2 * (if Even r then r / 2 else r : ℕ) := by
  have ht := (UnrolledSl2.ModifiedTraceSanity.isModifiedTrace_iff (r := r)).2 rfl
  have key : IsModularityParameter (WeightModuleB.twist r) (WeightModuleB.hasDegree r)
      (Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) (sigmaModule r)
      (isProjective (WeightModuleB r)) (UnrolledSl2.modifiedTrace r)
      (fun g => UnrolledModular.typicalSet r (s g)) ((r : ℂ) ^ 2 * WeightModuleB.sigmaPeriod r) :=
    ⟨UnrolledModular.isRelativeModular hr h4 ht hs,
      mul_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.2 (NeZero.ne r)))
        (Nat.cast_ne_zero.2 (WeightModuleB.sigmaPeriod_pos (r := r)).ne'),
      fun g hg h hh U hU => (UnrolledModular.modularity hr ht hs hg hh hU).2⟩
  refine ⟨fun h => ?_, fun h => h ▸ key⟩
  obtain ⟨g, hg⟩ := h.1.exists_notMem
  exact eq_of_isSimple h key hg ((WeightModuleB.hasDegree_typicalModule_iff (s g) _).2 (hs g))
    (WeightModuleB.isSimple_typicalModule (s g))

end Unrolled

section Pointed

/-- Value. The toric code is a modular category with four simple objects, all of dimension `1`. With
the trivial grading its modularity parameter is `4`, and `4 c ^ 2` when all dimensions are
multiplied by `c`. -/
theorem isModularityParameter_toric {c : ℚ} (hc : c ≠ 0) (ζ : ℚ) :
    IsModularityParameter (quadraticTwist (toricBicharacter ℚ)) ToricModular.allDegrees ∅
        (fun _ : Unit => 𝟙_ (Pointed (toricBicharacter ℚ))) (isProjective _)
        (ToricModular.scaledTrace c)
        (fun _ => allObjects (toricBicharacter ℚ)) ζ ↔ ζ = 4 * c ^ 2 := by
  have key : IsModularityParameter (quadraticTwist (toricBicharacter ℚ)) ToricModular.allDegrees ∅
      (fun _ : Unit => 𝟙_ (Pointed (toricBicharacter ℚ))) (isProjective _)
      (ToricModular.scaledTrace c) (fun _ => allObjects (toricBicharacter ℚ)) (4 * c ^ 2) :=
    ⟨ToricModular.isRelativeModular hc, by positivity,
      fun _ _ _ _ U _ => ToricModular.modularity hc U⟩
  exact ⟨fun h => eq_of_isSimple h key (Set.notMem_empty ()) (V := ⟨0⟩) rfl (isSimple _),
    fun h => h ▸ key⟩

/-- Non-example. When all simple objects are left out of the representatives, the toric code has no
modularity parameter. -/
theorem not_isModularityParameter_empty (ζ : ℚ) :
    ¬ IsModularityParameter (quadraticTwist (toricBicharacter ℚ)) ToricModular.allDegrees ∅
      (fun _ : Unit => 𝟙_ (Pointed (toricBicharacter ℚ))) (isProjective _)
      (ToricModular.scaledTrace 1) (fun _ => ∅) ζ := fun h => by
  obtain ⟨U, hU⟩ := h.1.nonempty_of_isSimple (Set.notMem_empty ()) (V := ⟨0⟩) rfl (isSimple _)
  exact absurd hU (Finset.notMem_empty U)

/-- Non-example. The category of `ℤ/2`-graded vector spaces with the symmetric braiding is not
modular and has no modularity parameter. -/
theorem not_isModularityParameter_trivial (ζ : ℚ) :
    ¬ IsModularityParameter (quadraticTwist (trivialBicharacter ℚ (ZMod 2)))
      (fun (_ : Unit) _ => True) ∅ (fun _ : Unit => 𝟙_ (Pointed (trivialBicharacter ℚ (ZMod 2))))
      (isProjective _) scalarTrace (fun _ => allObjects (trivialBicharacter ℚ (ZMod 2))) ζ := by
  intro h
  have hd (x : Pointed (trivialBicharacter ℚ (ZMod 2))) :
      modifiedDim (isProjective _) scalarTrace x = 1 :=
    (modifiedDim_of_mem _ _ (projective x)).trans (by simp [scalarTrace])
  have h1 := (h.2.2 () (Set.notMem_empty _) () (Set.notMem_empty _) ⟨0⟩ (mem_allObjects _)).2 ⟨1⟩
    (mem_allObjects _) (fun e => zero_ne_one (congrArg Pointed.deg e))
  simp only [hd] at h1
  have h2 := (scalar_sum_openHopfLink _ _ _).symm.trans
    ((congrArg scalar h1).trans (scalar_zero _ _))
  simp [trivialBicharacter] at h2

end Pointed

end Published3.ModularityParameterSanity
