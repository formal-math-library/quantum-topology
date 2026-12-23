/-
Tests for the decomposition of a weight module by degree.
-/
import Canon.Published3.UnrolledSl2.HomogeneousPart
import Canon.QuantumGroup.UnrolledWeight.Sanity

/-!
# Tests for `Published3.UnrolledSl2.homogeneousDecomposition`

* The part labelled `g` has degree `g`.
* The component of degree `g` of a weight vector; a module with weights `0` and `r`, `r` odd, whose
  parts of degrees `0` and `1` contain one vector of a basis each.
* Every morphism of weight modules respects the decompositions.
* A module is homogeneous of degree `g` exactly when it is its part of degree `g`.
* The parts are determined by the module and their degrees.
-/

namespace Published3.UnrolledSl2.HomogeneousPartSanity

open CategoryTheory Limits QuantumGroup QuantumGroup.UnrolledSl2

variable {r : ℕ}

/-- Value. The part labelled `g` is homogeneous of degree `g`. -/
theorem hasDegree_part (X : WeightModuleB r) (g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    WeightModuleB.hasDegree r g ((homogeneousDecomposition X).1 g) :=
  hasDegree_homogeneousModule X g

open Classical in
/-- Value. A vector whose weight lies in the class `g` is its own component of degree `g`, and the
component of degree `g` of a vector with a weight in another class is zero. -/
theorem component_apply (X : WeightModuleB r) (g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (μ : ℂ)
    (v : X.obj.V) (hv : X.obj.ρ H v = μ • v) :
    ((homogeneousDecomposition X).2.bicone.ι g).hom.1
        (((homogeneousDecomposition X).2.bicone.π g).hom.1 v) =
      if (μ : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = g then v else 0 :=
  projection_apply X g μ v hv

/-- Example. For odd `r` there is a weight module with a basis of two vectors of the weights `0` and
`r`. The first is its own component of degree `0` and has no component of degree `1`, and for the
second it is the opposite. -/
theorem exists_component (r : ℕ) (hr : Odd r) :
    ∃ (X : WeightModuleB r) (b : Module.Basis (Fin 2) ℂ X.obj.V),
      ((homogeneousDecomposition X).2.bicone.π ((0 : ℂ) : ℂ ⧸ _) ≫
        (homogeneousDecomposition X).2.bicone.ι _).hom.1 (b 0) = b 0 ∧
      ((homogeneousDecomposition X).2.bicone.π ((0 : ℂ) : ℂ ⧸ _) ≫
        (homogeneousDecomposition X).2.bicone.ι _).hom.1 (b 1) = 0 ∧
      ((homogeneousDecomposition X).2.bicone.π ((1 : ℂ) : ℂ ⧸ _) ≫
        (homogeneousDecomposition X).2.bicone.ι _).hom.1 (b 0) = 0 ∧
      ((homogeneousDecomposition X).2.bicone.π ((1 : ℂ) : ℂ ⧸ _) ≫
        (homogeneousDecomposition X).2.bicone.ι _).hom.1 (b 1) = b 1 := by
  obtain ⟨X, b, -, -, h0, h1, -⟩ := exists_not_hasDegree r hr
  obtain ⟨k, rfl⟩ := hr
  have h0' : X.obj.ρ H (b 0) = (0 : ℂ) • b 0 := by rw [h0, zero_smul]
  have e1 : (((2 * k + 1 : ℕ) : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = ((1 : ℂ) : ℂ ⧸ _) :=
    (QuotientAddGroup.eq).2 ⟨-k, by simp; ring⟩
  have e2 : ((0 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) ≠ ((1 : ℂ) : ℂ ⧸ _) := by
    intro h
    obtain ⟨m, hm⟩ := (QuotientAddGroup.eq).1 h
    have hm' : ((2 * m : ℤ) : ℂ) = ((1 : ℤ) : ℂ) := by
      push_cast
      simpa [mul_comm] using hm
    have := Int.cast_injective hm'
    omega
  exact ⟨X, b, (component_apply X _ 0 _ h0').trans (if_pos rfl),
    (component_apply X _ _ _ h1).trans (if_neg (e1 ▸ e2.symm)),
    (component_apply X _ 0 _ h0').trans (if_neg e2),
    (component_apply X _ _ _ h1).trans (if_pos e1)⟩

/-- Property. Every morphism of weight modules respects the decompositions. -/
theorem component_naturality {X Y : WeightModuleB r} (f : X ⟶ Y)
    (g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    f ≫ (homogeneousDecomposition Y).2.bicone.π g ≫ (homogeneousDecomposition Y).2.bicone.ι g =
      (homogeneousDecomposition X).2.bicone.π g ≫
        (homogeneousDecomposition X).2.bicone.ι g ≫ f := by
  classical
  refine hom_ext_weight fun μ v hv => ?_
  have hf : Y.obj.ρ H (f.hom.1 v) = μ • f.hom.1 v := by
    rw [← map_smul, ← hv]
    exact (LinearMap.congr_fun (f.hom.2 H) v).symm
  refine (component_apply Y g μ _ hf).trans (Eq.trans ?_
    (congrArg f.hom.1 (component_apply X g μ v hv)).symm)
  split_ifs
  · rfl
  · exact (map_zero _).symm

/-- Property. A module is homogeneous of degree `g` exactly when it is its part of degree `g`. -/
theorem hasDegree_iff (X : WeightModuleB r) (g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    WeightModuleB.hasDegree r g X ↔
      (homogeneousDecomposition X).2.bicone.π g ≫
        (homogeneousDecomposition X).2.bicone.ι g = 𝟙 X := by
  classical
  constructor
  · intro hX
    refine hom_ext_weight fun μ v hv => (component_apply X g μ v hv).trans ?_
    by_cases hv0 : v = 0
    · subst hv0
      exact (ite_self _).trans (map_zero _).symm
    · exact if_pos (hX μ (Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.2 hv, hv0⟩))
  · intro hX μ hμ
    obtain ⟨v, hv, hv0⟩ := hμ.exists_hasEigenvector
    have h := (LinearMap.congr_fun (congrArg (fun f => f.hom.1) hX) v).symm.trans
      (component_apply X g μ v (Module.End.mem_eigenspace_iff.1 hv))
    by_contra hg
    exact hv0 (h.trans (if_neg hg))

/-- Property. The parts are determined by the module and their degrees: if a module is the direct
sum of modules `F g` of degree `g`, then `F g` is isomorphic to its part of degree `g`. -/
theorem nonempty_iso (X : WeightModuleB r)
    (F : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) → WeightModuleB r) (b : Bicone F)
    (hb : b.IsBilimit) (hF : ∀ g, WeightModuleB.hasDegree r g (F g)) (e : b.pt ≅ X)
    (g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    Nonempty (F g ≅ homogeneousModule X g) := by
  have h1 (f : F g ⟶ X) : f ≫ toHomogeneousModule X g ≫ ofHomogeneousModule X g = f :=
    (component_naturality f g).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ f) ((hasDegree_iff _ g).1 (hF g))).trans (Category.id_comp f)))
  have h2 (f : homogeneousModule X g ⟶ b.pt) : f ≫ b.π g ≫ b.ι g = f :=
    hb.isLimit.hom_ext fun ⟨h⟩ => by
      show (f ≫ b.π g ≫ b.ι g) ≫ b.π h = f ≫ b.π h
      by_cases hgh : g = h
      · subst hgh
        simp
      · rw [eq_zero_of_hasDegree (hasDegree_homogeneousModule X g) (hF h) hgh (f ≫ b.π h)]
        simp [bicone_ι_π_ne b hgh]
  refine ⟨⟨b.ι g ≫ e.hom ≫ toHomogeneousModule X g, ofHomogeneousModule X g ≫ e.inv ≫ b.π g,
    ?_, ?_⟩⟩
  · have := h1 (b.ι g ≫ e.hom)
    simp only [Category.assoc] at this ⊢
    rw [reassoc_of% this]
    simp
  · have := h2 (ofHomogeneousModule X g ≫ e.inv)
    simp only [Category.assoc] at this ⊢
    rw [reassoc_of% this, e.inv_hom_id_assoc]
    exact bicone_ι_π_self (homogeneousDecomposition X).2.bicone g

end Published3.UnrolledSl2.HomogeneousPartSanity
