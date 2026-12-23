import Canon.Lemmas.PDG.Box.Cone
import Canon.Lemmas.PDG.Derived.Sums
import Canon.Published3.PDG.DirectSum

/-!
# Tests for direct sums of p-DG modules

* Every family of p-DG modules has a direct sum, in which an element is homogeneous exactly when its
  components are.
* The direct sums are the coproducts in the category of p-DG modules. They are coproducts in the
  homotopy category as well.
* The direct sum of one module is this module. Two copies of the identity of a nonzero module are
  not the inclusions of a direct sum, and only the zero module is the sum of the empty family.
-/

namespace Published3.PDG.DirectSumSanity

open CategoryTheory Limits DirectSum

universe u

variable {k : Type u} [CommRing k] {p : ℕ} {δ : ℤ} {A : PDG.Alg k p δ}

section Family

variable {ι : Type u} {M : ι → PDG.Mod A} {S : PDG.Mod A} {inj : ∀ i, M i ⟶ S}

/-- Morphisms out of a sum that agree on the summands are equal. -/
theorem sum_hom_ext {f g : PDG.Mod.sum M ⟶ S}
    (h : ∀ i, PDG.Mod.sumι M i ≫ f = PDG.Mod.sumι M i ≫ g) : f = g := by
  classical
  refine PDG.Mod.Hom.ext (DirectSum.linearMap_ext A.carrier fun i => ?_)
  exact congrArg PDG.Mod.Hom.toLinearMap (h i)

/-- The sums of the library are coproducts in the category of p-DG modules. -/
theorem isColimit_sum (M : ι → PDG.Mod A) :
    Nonempty (IsColimit (Cofan.mk (PDG.Mod.sum M) (PDG.Mod.sumι M))) :=
  ⟨Cofan.IsColimit.mk _ (fun c => PDG.Mod.sumDesc c.inj) (fun _ i => PDG.Mod.sumι_desc _ i)
    fun _ _ hm => sum_hom_ext fun i => (hm i).trans (PDG.Mod.sumι_desc _ i).symm⟩

variable [DecidableEq ι]

/-- The morphism out of the sum of a family in the library is an isomorphism for a direct sum. -/
theorem isDirectSum_iff_isIso : IsDirectSum inj ↔ IsIso (PDG.Mod.sumDesc inj) := by
  obtain rfl : ‹DecidableEq ι› = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  refine ⟨fun h => PDG.Mod.isIso_of_bijective _ h, fun h => ?_⟩
  refine Function.bijective_iff_has_inverse.2 ⟨(inv (PDG.Mod.sumDesc inj)).toLinearMap, fun x => ?_,
    fun x => ?_⟩
  · exact LinearMap.congr_fun (congrArg PDG.Mod.Hom.toLinearMap
      (IsIso.hom_inv_id (PDG.Mod.sumDesc inj))) x
  · exact LinearMap.congr_fun (congrArg PDG.Mod.Hom.toLinearMap
      (IsIso.inv_hom_id (PDG.Mod.sumDesc inj))) x

/-- Example. Every family of p-DG modules has a direct sum. -/
theorem exists_isDirectSum (M : ι → PDG.Mod A) :
    ∃ (S : PDG.Mod A) (inj : ∀ i, M i ⟶ S), IsDirectSum inj := by
  refine ⟨PDG.Mod.sum M, PDG.Mod.sumι M, isDirectSum_iff_isIso.2 ?_⟩
  have : PDG.Mod.sumDesc (PDG.Mod.sumι M) = 𝟙 _ :=
    sum_hom_ext fun i => (PDG.Mod.sumι_desc _ i).trans (Category.comp_id _).symm
  rw [this]
  infer_instance

/-- Property. An element of a direct sum is homogeneous exactly when its components are. -/
theorem toModule_mem_grading_iff (h : IsDirectSum inj) (x : ⨁ i, (M i).carrier) (e : ℤ) :
    DirectSum.toModule A.carrier ι S.carrier (fun i => (inj i).toLinearMap) x ∈ S.grading e ↔
      ∀ i, x i ∈ (M i).grading e := by
  have h' := isDirectSum_iff_isIso.1 h
  obtain rfl : ‹DecidableEq ι› = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  rw [← PDG.Mod.mem_sumGrading]
  refine ⟨fun hx => ?_, (PDG.Mod.sumDesc inj).map_mem e x⟩
  have h1 : (inv (PDG.Mod.sumDesc inj)).toLinearMap ((PDG.Mod.sumDesc inj).toLinearMap x) ∈
      PDG.Mod.sumGrading M e := (inv (PDG.Mod.sumDesc inj)).map_mem e _ hx
  have h2 : (inv (PDG.Mod.sumDesc inj)).toLinearMap ((PDG.Mod.sumDesc inj).toLinearMap x) = x :=
    LinearMap.congr_fun (congrArg PDG.Mod.Hom.toLinearMap
      (IsIso.hom_inv_id (PDG.Mod.sumDesc inj))) x
  rwa [h2] at h1

/-- Property. The direct sums are the coproducts in the category of p-DG modules. -/
theorem isDirectSum_iff_isColimit : IsDirectSum inj ↔ Nonempty (IsColimit (Cofan.mk S inj)) := by
  rw [isDirectSum_iff_isIso]
  obtain ⟨hc⟩ := isColimit_sum M
  have hd : hc.desc (Cofan.mk S inj) = PDG.Mod.sumDesc inj :=
    sum_hom_ext fun i => (hc.fac _ ⟨i⟩).trans (PDG.Mod.sumι_desc _ i).symm
  rw [← hd]
  exact ⟨fun h => ⟨IsColimit.ofPointIso hc⟩, fun ⟨h⟩ => (hc.coconePointUniqueUpToIso h).isIso_hom⟩

/-- Property. A direct sum of p-DG modules is their coproduct in the homotopy category. -/
theorem isColimit_toHomotopy (h : IsDirectSum inj) :
    Nonempty (IsColimit (Cofan.mk ((PDG.toHomotopy A).obj S) fun i =>
      (PDG.toHomotopy A).map (inj i))) := by
  have := isDirectSum_iff_isIso.1 h
  have hd : (PDG.isColimitSumCofan M).desc (Cofan.mk ((PDG.toHomotopy A).obj S) fun i =>
      (PDG.toHomotopy A).map (inj i)) = (PDG.toHomotopy A).map (PDG.Mod.sumDesc inj) :=
    (PDG.isColimitSumCofan M).hom_ext fun ⟨i⟩ => ((PDG.isColimitSumCofan M).fac _ ⟨i⟩).trans
      ((congrArg (PDG.toHomotopy A).map (PDG.Mod.sumι_desc inj i)).symm.trans
        ((PDG.toHomotopy A).map_comp _ _))
  have : IsIso ((PDG.isColimitSumCofan M).desc (Cofan.mk ((PDG.toHomotopy A).obj S) fun i =>
      (PDG.toHomotopy A).map (inj i))) := by
    rw [hd]
    exact Functor.map_isIso _ _
  exact ⟨IsColimit.ofPointIso (PDG.isColimitSumCofan M)⟩

end Family

/-- Example. A module is the direct sum of the family that consists of this module. -/
theorem isDirectSum_unit (M : PDG.Mod A) : IsDirectSum fun _ : Unit => 𝟙 M := by
  have h : toModule A.carrier Unit M.carrier (fun _ => LinearMap.id) =
      (DirectSum.lid A.carrier M.carrier Unit).toLinearMap :=
    linearMap_ext A.carrier fun i => LinearMap.ext fun m => by
      rw [LinearMap.comp_apply, toModule_lof]
      exact ((DirectSum.lid A.carrier M.carrier Unit).apply_symm_apply m).symm
  show Function.Bijective (toModule A.carrier Unit M.carrier fun _ => LinearMap.id)
  rw [h]
  exact (DirectSum.lid A.carrier M.carrier Unit).bijective

/-- Non-example. Two copies of the identity are the inclusions of a direct sum for the zero module
only. -/
theorem isDirectSum_bool_iff (M : PDG.Mod A) :
    IsDirectSum (fun _ : Bool => 𝟙 M) ↔ Subsingleton M.carrier := by
  refine ⟨fun h => subsingleton_of_forall_eq 0 fun m => ?_, fun h => ?_⟩
  · have := h.1 (a₁ := lof A.carrier Bool (fun _ => M.carrier) true m)
      (a₂ := lof A.carrier Bool (fun _ => M.carrier) false m) (by rw [toModule_lof, toModule_lof])
    simpa [lof_eq_of, of_eq_of_ne] using congrArg (fun x => x true) this
  · have : Subsingleton (⨁ _ : Bool, M.carrier) := ⟨fun x y => DFinsupp.ext fun i => Subsingleton.elim _ _⟩
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun m => ⟨0, Subsingleton.elim _ _⟩⟩

/-- Non-example. The direct sum of the empty family is the zero module only. -/
theorem isDirectSum_empty_iff (M : Empty → PDG.Mod A) (S : PDG.Mod A) (inj : ∀ i, M i ⟶ S) :
    IsDirectSum inj ↔ Subsingleton S.carrier := by
  have : Subsingleton (⨁ i, (M i).carrier) := ⟨fun x y => DFinsupp.ext fun i => i.elim⟩
  refine ⟨fun h => subsingleton_of_forall_eq 0 fun m => ?_,
    fun h => ⟨fun _ _ _ => Subsingleton.elim _ _, fun m => ⟨0, Subsingleton.elim _ _⟩⟩⟩
  obtain ⟨x, rfl⟩ := h.2 m
  rw [Subsingleton.elim x 0, map_zero]

end Published3.PDG.DirectSumSanity
