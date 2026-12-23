/-
Tests for the direct sum of weight representations.
-/
import Canon.Published3.QuantumGroup.WeightRepSum
import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# The direct sum of weight representations, tested

The direct sum is the coproduct in the category of weight representations.
-/

namespace Published3.QuantumGroup.WeightRep.SumSanity

universe u

open CategoryTheory DirectSum _root_.QuantumGroup

variable {I : Type*} {C : CartanDatum I} {X : Type*} [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ}
  {D : ∀ i j, h i (α j) = C.cartan i j} {k : Type u} [CommRing k] {q : kˣ}
  {ι : Type} (M : ι → WeightRep D k q)

/-- Morphisms of the summands to one weight representation are the components of one morphism of the
direct sum, if the underlying maps of the summands to the direct sum are the inclusions. -/
theorem existsUnique_of_incl [DecidableEq ι] (c : ∀ j, M j ⟶ directSum M)
    (hc : ∀ j, (c j).1 = lof k ι (fun j => (M j).V) j) (N : WeightRep D k q) (f : ∀ j, M j ⟶ N) :
    ∃! g : directSum M ⟶ N, ∀ j, c j ≫ g = f j := by
  let φ (j : ι) : (M j).V →ₗ[k] N.V := (f j).1
  let g : (⨁ j, (M j).V) →ₗ[k] N.V := toModule k ι N.V φ
  have hg (j : ι) (v : (M j).V) : g (lof k ι (fun j => (M j).V) j v) = φ j v :=
    toModule_lof (M := fun j => (M j).V) (φ := φ) k j v
  have hE (i : I) : g ∘ₗ (directSum M).E i = N.E i ∘ₗ g := by
    refine DirectSum.linearMap_ext k fun j => LinearMap.ext fun v => ?_
    have h1 : (directSum M).E i (lof k ι (fun j => (M j).V) j v) =
        lof k ι (fun j => (M j).V) j ((M j).E i v) := lmap_lof (fun j => (M j).E i) j v
    change g ((directSum M).E i (lof k ι (fun j => (M j).V) j v)) =
      N.E i (g (lof k ι (fun j => (M j).V) j v))
    rw [h1, hg, hg]
    exact LinearMap.congr_fun ((f j).2.1 i) v
  have hF (i : I) : g ∘ₗ (directSum M).F i = N.F i ∘ₗ g := by
    refine DirectSum.linearMap_ext k fun j => LinearMap.ext fun v => ?_
    have h1 : (directSum M).F i (lof k ι (fun j => (M j).V) j v) =
        lof k ι (fun j => (M j).V) j ((M j).F i v) := lmap_lof (fun j => (M j).F i) j v
    change g ((directSum M).F i (lof k ι (fun j => (M j).V) j v)) =
      N.F i (g (lof k ι (fun j => (M j).V) j v))
    rw [h1, hg, hg]
    exact LinearMap.congr_fun ((f j).2.2.1 i) v
  have hw (x : X) (v : ⨁ j, (M j).V) (hv : v ∈ (directSum M).weight x) : g v ∈ N.weight x := by
    classical
    rw [← sum_support_of v, map_sum]
    refine sum_mem fun j _ => ?_
    exact (hg j (v j)).symm ▸ (f j).2.2.2 x _ ((mem_weight_directSum M x v).1 hv j)
  refine ⟨⟨g, hE, hF, hw⟩, fun j => hom_ext (LinearMap.ext fun v => ?_), fun g' hg' => ?_⟩
  · exact (congrArg g (LinearMap.congr_fun (hc j) v)).trans (hg j v)
  · refine hom_ext (DirectSum.linearMap_ext k fun j => LinearMap.ext fun v => ?_)
    refine Eq.trans ?_ (hg j v).symm
    exact (congrArg g'.1 (LinearMap.congr_fun (hc j) v).symm).trans
      (LinearMap.congr_fun (congrArg Subtype.val (hg' j)) v)

/-- **The direct sum is the coproduct** of weight representations. -/
theorem exists_isColimit : ∃ c : ∀ j, M j ⟶ directSum M,
    Nonempty (Limits.IsColimit (Limits.Cofan.mk (directSum M) c)) := by
  classical
  let c (j : ι) : M j ⟶ directSum M := ⟨lof k ι (fun j => (M j).V) j,
    fun i => LinearMap.ext fun v => (lmap_lof (fun j => (M j).E i) j v).symm,
    fun i => LinearMap.ext fun v => (lmap_lof (fun j => (M j).F i) j v).symm,
    fun x _ hv => (mem_weight_directSum M x _).2 (component_lof_mem M hv)⟩
  have h (s : Limits.Cofan M) := existsUnique_of_incl M c (fun _ => rfl) s.pt s.inj
  exact ⟨c, ⟨Limits.Cofan.IsColimit.mk _ (fun s => (h s).choose) (fun s => (h s).choose_spec.1)
    fun s m hm => (h s).choose_spec.2 m hm⟩⟩

end Published3.QuantumGroup.WeightRep.SumSanity
