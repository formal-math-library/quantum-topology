/-
The direct sum of weight representations of a quantum group.
-/
import Canon.Lemmas.QuantumGroup.HadicDiagRep
import Canon.Published3.QuantumGroup.WeightRep

/-!
# The direct sum of weight representations

The direct sum of weight representations of a quantum group is the direct sum of the modules, on
which the quantum group acts componentwise.  It is their coproduct in the category of weight
representations.

## Main definition

* `Published3.QuantumGroup.WeightRep.directSum M`: the direct sum of the family `M`.
-/

universe u

open CategoryTheory DirectSum

noncomputable section

namespace Published3.QuantumGroup

open _root_.QuantumGroup

variable {I : Type*} {C : CartanDatum I} {X : Type*} [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ}
  {D : ∀ i j, h i (α j) = C.cartan i j} {k : Type u} [CommRing k] {q : kˣ}

namespace WeightRep

variable {ι : Type} (M : ι → WeightRep D k q)

/-- A vector of one summand has, in the direct sum, components of the same weight. -/
theorem component_lof_mem [DecidableEq ι] {j : ι} {x : X} {v : (M j).V} (hv : v ∈ (M j).weight x)
    (l : ι) : component k ι (fun j => (M j).V) l (lof k ι (fun j => (M j).V) j v) ∈
      (M l).weight x := by
  rw [component.of]
  split_ifs with hjl
  · subst hjl
    exact hv
  · exact zero_mem _

/-- The **direct sum** of a family of weight representations of a quantum group: the direct sum of
the modules.  A vector has weight `x` if all its components have weight `x`, and the operators `E_i`
and `F_i` act componentwise.

See more: standard textbooks
Convention: for any family of weight representations, finite or not; a vector has finitely many non-zero components. -/
def directSum : WeightRep D k q where
  V := ⨁ j, (M j).V
  weight x := ⨅ j, ((M j).weight x).comap (component k ι (fun j => (M j).V) j)
  iSupIndep_weight := by
    refine iSupIndep_def.2 fun x => Submodule.disjoint_def.2 fun v hv hv' => ?_
    refine ext_component k fun j => ?_
    rw [map_zero]
    refine Submodule.disjoint_def.1 (iSupIndep_def.1 (M j).iSupIndep_weight x) _
      (Submodule.mem_iInf _ |>.1 hv j) ?_
    have h := Submodule.mem_map_of_mem (f := component k ι (fun j => (M j).V) j) hv'
    simp only [Submodule.map_iSup] at h
    exact iSup₂_mono (fun _ _ => Submodule.map_le_iff_le_comap.2 (iInf_le _ j)) h
  iSup_weight := by
    classical
    refine eq_top_iff.2 fun v hv => ?_
    clear hv
    induction v using DirectSum.induction_on with
    | zero => exact zero_mem _
    | of j v =>
      have h := (M j).iSup_weight ▸ Submodule.mem_top (x := v)
      have h' := Submodule.mem_map_of_mem (f := lof k ι (fun j => (M j).V) j) h
      rw [Submodule.map_iSup] at h'
      refine iSup_mono (fun x => Submodule.map_le_iff_le_comap.2 fun w hw => ?_) h'
      exact (Submodule.mem_iInf _).2 fun l => component_lof_mem M hw l
    | add v w hv hw => exact add_mem hv hw
  E i := lmap fun j => (M j).E i
  F i := lmap fun j => (M j).F i
  E_mem i x v hv := (Submodule.mem_iInf _).2 fun j =>
    (M j).E_mem i x _ ((Submodule.mem_iInf _).1 hv j)
  F_mem i x v hv := (Submodule.mem_iInf _).2 fun j =>
    (M j).F_mem i x _ ((Submodule.mem_iInf _).1 hv j)
  lie_self i x v hv := ext_component k fun j =>
    (M j).lie_self i x _ ((Submodule.mem_iInf _).1 hv j)
  lie_of_ne i l hil := LinearMap.ext fun v => ext_component k fun j =>
    LinearMap.congr_fun ((M j).lie_of_ne i l hil) _
  serre_E i l hil := LinearMap.ext fun v => ext_component k fun j => by
    rw [apply_qSerre_of_comp (component k ι (fun j => (M j).V) j) (a' := (M j).E i)
      (b' := (M j).E l) rfl rfl, (M j).serre_E i l hil]
    rfl
  serre_F i l hil := LinearMap.ext fun v => ext_component k fun j => by
    rw [apply_qSerre_of_comp (component k ι (fun j => (M j).V) j) (a' := (M j).F i)
      (b' := (M j).F l) rfl rfl, (M j).serre_F i l hil]
    rfl

/-- A vector of a direct sum has weight `x` if all its components have weight `x`. -/
theorem mem_weight_directSum (x : X) (v : ⨁ j, (M j).V) :
    v ∈ (directSum M).weight x ↔ ∀ j, v j ∈ (M j).weight x :=
  Submodule.mem_iInf fun j => ((M j).weight x).comap (component k ι (fun j => (M j).V) j)

end WeightRep

end Published3.QuantumGroup

end
