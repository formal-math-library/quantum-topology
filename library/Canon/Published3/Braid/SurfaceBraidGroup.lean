/-
The braid group of a surface.
-/
import Canon.Published3.Braid.SurfaceBraid
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.Topology.Separation.Basic

/-!
# The braid group of a surface

The homotopy classes of the braids of a surface based at some of its points form a group.  The pure
braids, whose points all return to their own places, form a subgroup.

## Main definitions

* `Published3.SurfaceBraidGroup P`: the braid group based at the points `P i`.
* `Published3.SurfaceBraidGroup.pure P`: the pure braid group.
-/

namespace Published3

open unitInterval

universe u v

namespace SurfaceBraid

variable {X : Type u} [TopologicalSpace X] {ι : Type v} {P : ι ↪ X}

theorem trans_strand (α β : SurfaceBraid P) (i : ι) :
    (α.trans β).strand i = (α.strand i).trans (β.strand (α.perm i)) := rfl

theorem reverse_strand_apply (β : SurfaceBraid P) (i : ι) (t : I) :
    β.reverse.strand i t = β.strand (β.perm.symm i) (σ t) := rfl

/-- Braids that run through the same motion `F` at different speeds are homotopic. -/
theorem homotopic_of_factor {α β : SurfaceBraid P} (F : ι → I → X) (hF : ∀ i, Continuous (F i))
    (hinj : ∀ t, Function.Injective fun i => F i t) (φ : I × I → I) (hφ : Continuous φ)
    (h0 : ∀ s i, F i (φ (s, 0)) = P i) (h1 : ∀ s i, F i (φ (s, 1)) = P (α.perm i))
    (hα : ∀ i t, F i (φ (0, t)) = α.strand i t) (hβ : ∀ i t, F i (φ (1, t)) = β.strand i t) :
    Homotopic α β :=
  ⟨fun s => ⟨α.perm, fun i => ⟨⟨fun t => F i (φ (s, t)), (hF i).comp (hφ.comp (by fun_prop))⟩,
    h0 s i, h1 s i⟩, fun _ => hinj _⟩, fun i => (hF i).comp hφ, ext hα, ext hβ⟩

theorem Homotopic.refl (α : SurfaceBraid P) : Homotopic α α :=
  ⟨fun _ => α, fun i => (α.strand i).continuous.comp continuous_snd, rfl, rfl⟩

theorem Homotopic.symm {α β : SurfaceBraid P} : Homotopic α β → Homotopic β α :=
  fun ⟨γ, hγ, h0, h1⟩ => ⟨fun s => γ (σ s),
    fun i => (hγ i).comp (by fun_prop : Continuous fun p : I × I => (σ p.1, p.2)),
    (congrArg γ symm_zero).trans h1, (congrArg γ symm_one).trans h0⟩

theorem Homotopic.trans {α β δ : SurfaceBraid P} :
    Homotopic α β → Homotopic β δ → Homotopic α δ := by
  rintro ⟨γ, hγ, rfl, h1⟩ ⟨γ', hγ', h0, rfl⟩
  let a : I → I := fun s => Set.projIcc 0 1 zero_le_one (2 * (s : ℝ))
  let b : I → I := fun s => Set.projIcc 0 1 zero_le_one (2 * (s : ℝ) - 1)
  have ha : Continuous a := by fun_prop
  have hb : Continuous b := by fun_prop
  refine ⟨fun s => if (s : ℝ) ≤ 1 / 2 then γ (a s) else γ' (b s), fun i => ?_, ?_, ?_⟩
  · refine Continuous.congr (f := fun p : I × I => if (p.1 : ℝ) ≤ 1 / 2 then
      (γ (a p.1)).strand i p.2 else (γ' (b p.1)).strand i p.2) ?_ fun p =>
        (apply_ite (fun β : SurfaceBraid P => β.strand i p.2) _ _ _).symm
    refine continuous_if_le (by fun_prop) (by fun_prop)
      ((hγ i).comp (by fun_prop : Continuous fun p : I × I => (a p.1, p.2))).continuousOn
      ((hγ' i).comp (by fun_prop : Continuous fun p : I × I => (b p.1, p.2))).continuousOn ?_
    intro p hp
    have e1 : a p.1 = 1 := by
      simp only [a, hp]; exact Set.projIcc_of_right_le _ (by norm_num)
    have e0 : b p.1 = 0 := by
      simp only [b, hp]; exact Set.projIcc_of_le_left _ (by norm_num)
    rw [e1, e0, h1, h0]
  · have e0 : a 0 = 0 := Set.projIcc_of_le_left _ (by norm_num)
    simp [e0]
  · have e1 : b 1 = 1 := Set.projIcc_of_right_le _ (by norm_num)
    norm_num [e1]

/-- The braids of a continuous family have the same permutation. -/
theorem perm_eq_of_continuous [T1Space X] [Finite ι] {γ : I → SurfaceBraid P}
    (hγ : ∀ i, Continuous fun p : I × I => (γ p.1).strand i p.2) (s s' : I) :
    (γ s).perm = (γ s').perm := Equiv.ext fun i => P.injective <| by
  rw [← ((γ s).strand i).target, ← ((γ s').strand i).target]
  refine (isPreconnected_univ (α := I)).constant_of_mapsTo (f := fun s => (γ s).strand i 1)
    (T := Set.range P) (Set.finite_range _).isDiscrete
    ((hγ i).comp (by fun_prop : Continuous fun s : I => (s, (1 : I)))).continuousOn
    (fun s _ => ?_) (Set.mem_univ _) (Set.mem_univ _)
  exact ⟨_, ((γ s).strand i).target.symm⟩

/-- Homotopic braids have the same permutation. -/
theorem Homotopic.perm_eq [T1Space X] [Finite ι] {α β : SurfaceBraid P} :
    Homotopic α β → α.perm = β.perm := by
  rintro ⟨γ, hγ, rfl, rfl⟩
  exact perm_eq_of_continuous hγ 0 1

/-- The product is compatible with homotopy. -/
theorem Homotopic.trans_congr [T1Space X] [Finite ι] {α α' β β' : SurfaceBraid P} :
    Homotopic α α' → Homotopic β β' → Homotopic (α.trans β) (α'.trans β') := by
  rintro ⟨γ, hγ, rfl, rfl⟩ ⟨δ, hδ, rfl, rfl⟩
  refine ⟨fun s => (γ s).trans (δ s), fun i => ?_, rfl, rfl⟩
  refine Path.trans_continuous_family (fun s => (γ s).strand i) (hγ i)
    (fun s => (δ s).strand ((γ s).perm i)) ((hδ ((γ 0).perm i)).congr fun p => ?_)
  rw [perm_eq_of_continuous hγ 0 p.1]
  rfl

/-- Running braids backwards is compatible with homotopy. -/
theorem Homotopic.reverse [T1Space X] [Finite ι] {α β : SurfaceBraid P} :
    Homotopic α β → Homotopic α.reverse β.reverse := by
  rintro ⟨γ, hγ, rfl, rfl⟩
  refine ⟨fun s => (γ s).reverse, fun i => ?_, rfl, rfl⟩
  refine ((hγ ((γ 0).perm.symm i)).comp
    (by fun_prop : Continuous fun p : I × I => (p.1, σ p.2))).congr fun p => ?_
  rw [perm_eq_of_continuous hγ 0 p.1]
  rfl

/-- A braid run at another speed is homotopic to the braid. -/
theorem homotopic_of_reparam {α β : SurfaceBraid P} (a : I → I) (ha : Continuous a) (h0 : a 0 = 0)
    (h1 : a 1 = 1) (h : ∀ i t, α.strand i t = β.strand i (a t)) : Homotopic α β := by
  have hp : β.perm = α.perm := Equiv.ext fun i => P.injective <| by
    rw [← (α.strand i).target, ← (β.strand i).target, h, h1]
  let φ : I × I → I := fun p => ⟨(1 - (p.1 : ℝ)) * a p.2 + p.1 * p.2,
    (convex_Icc (0 : ℝ) 1) (a p.2).2 p.2.2 (sub_nonneg.2 p.1.2.2) p.1.2.1 (sub_add_cancel _ _)⟩
  have e0 : ∀ s, φ (s, 0) = 0 := fun s => Subtype.ext (by simp [φ, h0])
  have e1 : ∀ s, φ (s, 1) = 1 := fun s => Subtype.ext (by simp [φ, h1])
  refine homotopic_of_factor (fun i => β.strand i) (fun i => (β.strand i).continuous) β.injective φ
    (by fun_prop) (fun s i => ?_) (fun s i => ?_) (fun i t => ?_) fun i t => ?_
  · rw [e0, Path.source]
  · rw [e1, Path.target, hp]
  · rw [h]; exact congrArg _ (Subtype.ext (by simp [φ]))
  · exact congrArg _ (Subtype.ext (by simp [φ]))

theorem trans_assoc (α β γ : SurfaceBraid P) :
    Homotopic ((α.trans β).trans γ) (α.trans (β.trans γ)) :=
  homotopic_of_reparam (fun t => ⟨Path.Homotopy.transAssocReparamAux t,
      Path.Homotopy.transAssocReparamAux_mem_I t⟩) (by fun_prop)
    (Subtype.ext Path.Homotopy.transAssocReparamAux_zero)
    (Subtype.ext Path.Homotopy.transAssocReparamAux_one) fun i t =>
    DFunLike.congr_fun (Path.Homotopy.trans_assoc_reparam (α.strand i) (β.strand (α.perm i))
      (γ.strand (β.perm (α.perm i)))) t

theorem trans_refl (α : SurfaceBraid P) : Homotopic (α.trans (refl P)) α :=
  homotopic_of_reparam (fun t => ⟨Path.Homotopy.transReflReparamAux t,
      Path.Homotopy.transReflReparamAux_mem_I t⟩) (by fun_prop)
    (Subtype.ext Path.Homotopy.transReflReparamAux_zero)
    (Subtype.ext Path.Homotopy.transReflReparamAux_one) fun i t =>
    DFunLike.congr_fun (Path.Homotopy.trans_refl_reparam (α.strand i)) t

/-- A braid followed by its inverse is homotopic to the braid without motion. -/
theorem trans_reverse (α : SurfaceBraid P) : Homotopic (α.trans α.reverse) (refl P) := by
  refine Homotopic.symm (homotopic_of_factor (fun i => α.strand i)
    (fun i => (α.strand i).continuous) α.injective (fun p =>
      ⟨Path.Homotopy.reflTransSymmAux p, Path.Homotopy.reflTransSymmAux_mem_I p⟩) (by fun_prop)
    (fun s i => ?_) (fun s i => ?_) (fun i t => ?_) fun i t => ?_)
  · exact (congrArg _ (Subtype.ext (by simp [Path.Homotopy.reflTransSymmAux]))).trans
      (α.strand i).source
  · exact (congrArg _ (Subtype.ext (by norm_num [Path.Homotopy.reflTransSymmAux]))).trans
      (α.strand i).source
  · exact (congrArg _ (Subtype.ext (by simp [Path.Homotopy.reflTransSymmAux]))).trans
      (α.strand i).source
  · refine ((Path.Homotopy.reflTransSymm (α.strand i)).apply_one t).trans ?_
    rw [trans_strand]
    refine (Path.trans_apply _ _ t).trans (Eq.trans ?_ (Path.trans_apply _ _ t).symm)
    split_ifs
    · rfl
    · rw [reverse_strand_apply, Equiv.symm_apply_apply]
      rfl

/-- Homotopy of braids is an equivalence relation. -/
instance setoid (P : ι ↪ X) : Setoid (SurfaceBraid P) :=
  ⟨Homotopic, Homotopic.refl, Homotopic.symm, Homotopic.trans⟩

end SurfaceBraid

/-- The braid group of the space `X` based at the distinct points `P i`: the homotopy classes of the
braids based at these points, multiplied by running one braid after the other.

See more: paris-braid-groups-artin p.9
Convention: a set for every space and family of points; its group structure asks for finitely many points in a space whose points are closed, as in a surface. -/
def SurfaceBraidGroup {X : Type u} [TopologicalSpace X] {ι : Type v} (P : ι ↪ X) : Type _ :=
  Quotient (SurfaceBraid.setoid P)

namespace SurfaceBraidGroup

open SurfaceBraid

variable {X : Type u} [TopologicalSpace X] {ι : Type v} {P : ι ↪ X}

/-- The class of a braid. -/
def mk (β : SurfaceBraid P) : SurfaceBraidGroup P := Quotient.mk _ β

variable [T1Space X] [Finite ι]

/-- The group structure: the product is that of braids, the unit the class of the braid in which no
point moves, and the inverse is given by running braids backwards. -/
noncomputable instance : Group (SurfaceBraidGroup P) :=
  letI : Mul (SurfaceBraidGroup P) :=
    ⟨Quotient.map₂ SurfaceBraid.trans fun _ _ h _ _ h' => Homotopic.trans_congr h h'⟩
  letI : One (SurfaceBraidGroup P) := ⟨mk (refl P)⟩
  letI : Inv (SurfaceBraidGroup P) := ⟨Quotient.map reverse fun _ _ h => Homotopic.reverse h⟩
  Group.ofRightAxioms
    (by rintro ⟨α⟩ ⟨β⟩ ⟨γ⟩; exact Quotient.sound (trans_assoc α β γ))
    (by rintro ⟨α⟩; exact Quotient.sound (trans_refl α))
    (by rintro ⟨α⟩; exact Quotient.sound (trans_reverse α))

theorem mk_mul_mk (α β : SurfaceBraid P) : mk α * mk β = mk (α.trans β) := rfl

theorem mk_inv (β : SurfaceBraid P) : (mk β)⁻¹ = mk β.reverse := rfl

theorem one_def : (1 : SurfaceBraidGroup P) = mk (refl P) := rfl

/-- The permutation of a braid: the strand `i` ends at the point with the number `toPerm b i`. -/
def toPerm (b : SurfaceBraidGroup P) : Equiv.Perm ι :=
  Quotient.lift SurfaceBraid.perm (fun _ _ h => Homotopic.perm_eq h) b

/-- The pure braid group: the classes of the braids whose strands all end where they start.

See more: rolfsen-tutorial-braid-groups p.10 -/
def pure (P : ι ↪ X) : Subgroup (SurfaceBraidGroup P) where
  carrier := {b | toPerm b = 1}
  mul_mem' := by
    rintro ⟨α⟩ ⟨β⟩ (hα : α.perm = 1) (hβ : β.perm = 1)
    show α.perm.trans β.perm = 1
    rw [hα, hβ]
    rfl
  one_mem' := rfl
  inv_mem' := by
    rintro ⟨α⟩ (hα : α.perm = 1)
    show α.perm.symm = 1
    rw [hα]
    rfl

end SurfaceBraidGroup

end Published3
