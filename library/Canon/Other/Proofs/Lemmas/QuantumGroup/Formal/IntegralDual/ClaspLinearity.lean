import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CorePowers
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreUniqueness
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.StandardData

/-!
# Linearity of the clasp form

For standard data the values of the clasp form are linear in each of the two places.

## Main results

* `Canon.FormalQuantumGroup.IsClaspValue.sum_left`, `IsClaspValue.sum_right`.
-/

open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] [CharZero k] [Algebra ℚ k]
  {D : CartanDatum I} {d : I → kˣ} {w : List I} {x x' y y' : RootPower D.a d 1}
  {z z' : PowerSeries k}

namespace IsClaspValue

omit [CharZero k] in
/-- The form is homogeneous in the first place. -/
theorem smul_left (hv : IsClaspValue D d w x y z) (r : PowerSeries k) :
    IsClaspValue D d w (r • x) y (r * z) := by
  obtain ⟨h, e, c, he, hc, hy, hz⟩ := hv
  exact ⟨h, r • e, c, by simpa [Pi.smul_def, mul_smul] using he.smul r, hc, hy,
    by simpa [Pi.smul_def, mul_assoc] using hz.smul r⟩

omit [CharZero k] in
/-- The form is homogeneous in the second place. -/
theorem smul_right (hv : IsClaspValue D d w x y z) (r : PowerSeries k) :
    IsClaspValue D d w x (r • y) (r * z) := by
  obtain ⟨h, e, c, he, hc, hy, hz⟩ := hv
  exact ⟨h, e, r • c, he, hc.smul r, by simpa [Pi.smul_def, mul_smul] using hy.smul r,
    by simpa [Pi.smul_def, mul_left_comm] using hz.smul r⟩

/-- The form is additive in the second place. -/
theorem add_right (hv : IsClaspValue D d w x y z) (hv' : IsClaspValue D d w x y' z') :
    IsClaspValue D d w x (y + y') (z + z') := by
  obtain ⟨h, e, c, he, hc, hy, hz⟩ := hv
  obtain ⟨_, e', c', he', hc', hy', hz'⟩ := hv'
  obtain rfl := claspDual_coeff_unique h.isTopologicalBasis h.isUnit_det he he'
  exact ⟨h, e, c + c', he, hc.add hc', by simpa [Pi.add_def, add_smul] using hy.add hy',
    by simpa [Pi.add_def, mul_add] using hz.add hz'⟩

/-- The form is additive in the first place. -/
theorem add_left (hv : IsClaspValue D d w x y z) (hv' : IsClaspValue D d w x' y z') :
    IsClaspValue D d w (x + x') y (z + z') := by
  obtain ⟨h, e, c, he, hc, hy, hz⟩ := hv
  obtain ⟨_, e', c', he', hc', hy', hz'⟩ := hv'
  have ext1 : ∀ c : PBWIndex w → PowerSeries k,
      HasAdicSum (X : PowerSeries k) (fun J ↦ c J • coreTensorBasis D d w h fun _ ↦ J) y →
      HasAdicSum (X : PowerSeries k)
        (fun J : Fin 1 → PBWIndex w ↦ c (J 0) • coreTensorBasis D d w h J) y := fun c hc ↦ by
    convert hc.comp_equiv (Equiv.funUnique (Fin 1) (PBWIndex w)) using 2 with J
    simp [Function.comp, Equiv.funUnique, show (fun _ ↦ J 0) = J from
      funext fun i ↦ congrArg J (Subsingleton.elim _ _)]
  obtain rfl : c = c' := funext fun J ↦
    congrFun (coreTensorBasis_coeff_unique h.isTopologicalBasis (ext1 c hy) (ext1 c' hy'))
      fun _ ↦ J
  exact ⟨h, e + e', c, by simpa [Pi.add_def, add_smul] using he.add he', hc, hy,
    by simpa [Pi.add_def, add_mul] using hz.add hz'⟩

omit [CharZero k] in
/-- The second argument lies in the core subalgebra. -/
theorem mem_coreTensorPower (hv : IsClaspValue D d w x y z) (h : IsStandardData D d w) :
    y ∈ coreTensorPower D d w h 1 := by
  obtain ⟨_, -, c, -, hc, hy, -⟩ := hv
  exact h.mem_coreTensorPower_of_hasAdicSum hc (fun J ↦ h.coreTensorBasis_mem_coreTensorPower _) hy

/-- Finite combinations in the second place. -/
theorem sum_right {ι : Type*} {s : Finset ι} (r : ι → PowerSeries k) {f : ι → RootPower D.a d 1}
    {v : ι → PowerSeries k} (hv : IsClaspValue D d w x y z)
    (hf : ∀ i ∈ s, IsClaspValue D d w x (f i) (v i)) :
    IsClaspValue D d w x (∑ i ∈ s, r i • f i) (∑ i ∈ s, r i * v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hv.smul_right 0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ((hf i (Finset.mem_insert_self i s)).smul_right _).add_right
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Finite combinations in the first place. -/
theorem sum_left {ι : Type*} {s : Finset ι} (r : ι → PowerSeries k) {f : ι → RootPower D.a d 1}
    {v : ι → PowerSeries k} (hv : IsClaspValue D d w x y z)
    (hf : ∀ i ∈ s, IsClaspValue D d w (f i) y (v i)) :
    IsClaspValue D d w (∑ i ∈ s, r i • f i) y (∑ i ∈ s, r i * v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hv.smul_left 0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ((hf i (Finset.mem_insert_self i s)).smul_left _).add_left
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

end IsClaspValue

end Canon.FormalQuantumGroup

end
