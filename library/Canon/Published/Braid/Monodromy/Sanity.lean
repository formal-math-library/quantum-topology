import Canon.Braid.PlaneBraid
import Canon.Lemmas.Links.Braid.CoveringFamily
import Canon.Lemmas.Links.Braid.SquareRootFamily
import Canon.Published.Braid.Monodromy

/-!
# Tests of the braid monodromy
-/

namespace Published.Braid.MonodromyTest

open Function MulOpposite UnorderedConfigurationSpace unitInterval _root_.Braid SquareRoot

variable {X : Type*} [TopologicalSpace X] {n : ℕ} {E : X → Set ℂ} {x y z : X}

/-- The points at each time. -/
theorem points_eq {a : Path x y} {γ : Path (planeBase n) (planeBase n)}
    (h : loopGraph γ = {p | p.1 ∈ E (a p.2)}) (t : I) : points (γ t) = E (a t) :=
  Set.ext fun w => Set.ext_iff.1 h (w, t)

/-- There is at most one braid along a path. -/
theorem unique {a : Path x y} {b b' : ConfigBraidGroup n} (h : IsMonodromyAlong E a b)
    (h' : IsMonodromyAlong E a b') : b = b' := by
  obtain ⟨γ, hγ, rfl⟩ := h
  obtain ⟨γ', hγ', rfl⟩ := h'
  rw [graph_injective (hγ.trans hγ'.symm)]

/-- The braid along a path is swept out by strands that lift the family. -/
theorem exists_strandFamily {a : Path x y} {b : ConfigBraidGroup n} (h : IsMonodromyAlong E a b) :
    ∃ f : Fin n → I → ℂ, IsStrandFamily f ∧ ∀ t, Set.range (fun i => f i t) = E (a t) := by
  obtain ⟨γ, hγ, -⟩ := h
  obtain ⟨f, hf, -, -, hp⟩ := exists_strands γ (w₀ := orderedBase n) rfl
  have hend : ∀ t, γ t = planeBase n → Set.range (fun i => f i t) = braidEnds n := fun t ht => by
    rw [← hp, ht]
    rfl
  exact ⟨fun i => f i, ⟨fun i => (f i).continuous, hf, hend 0 γ.source, hend 1 γ.target⟩,
    fun t => (hp t).symm.trans (points_eq hγ t)⟩

/-- Strands that lift the family sweep out exactly one braid. -/
theorem existsUnique_of_strandFamily {a : Path x y} {f : Fin n → I → ℂ} (hf : IsStrandFamily f)
    (hE : ∀ t, Set.range (fun i => f i t) = E (a t)) :
    ∃! b : ConfigBraidGroup n, IsMonodromyAlong E a b := by
  have hend : ∀ t, Set.range (fun i => f i t) = braidEnds n → ∀ i, f i t ∈ braidEnds n :=
    fun t ht i => ht.subset (Set.mem_range_self i)
  let γ := strandPath (w₀ := orderedBase n) (fun i => ⟨f i, hf.continuous i⟩) hf.injective
    (hend 0 hf.range_zero) (hend 1 hf.range_one)
  refine ⟨_, ⟨γ, Set.ext fun p => ?_, rfl⟩, fun b hb => unique hb ⟨γ, Set.ext fun p => ?_, rfl⟩⟩ <;>
  · rw [Set.mem_ofPred_eq, ← hE]
    exact Iff.rfl

/-- Along a constant path the braid is trivial. -/
theorem isMonodromyAlong_refl (hE : E x = braidEnds n) :
    IsMonodromyAlong E (Path.refl x) (1 : ConfigBraidGroup n) :=
  ⟨Path.refl _, Set.ext fun p => by
    rw [Set.mem_ofPred_eq, Path.refl_apply, hE]
    exact Iff.rfl, rfl⟩

/-- Along two paths in turn the braids multiply, the first one on the left. -/
theorem IsMonodromyAlong.trans {a : Path x y} {a' : Path y z} {b b' : ConfigBraidGroup n}
    (h : IsMonodromyAlong E a b) (h' : IsMonodromyAlong E a' b') :
    IsMonodromyAlong E (a.trans a') (b * b') := by
  obtain ⟨γ, hγ, rfl⟩ := h
  obtain ⟨γ', hγ', rfl⟩ := h'
  refine ⟨γ.trans γ', Set.ext fun p => ?_, rfl⟩
  show p.1 ∈ points _ ↔ p.1 ∈ E _
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  · rw [points_eq hγ]
  · rw [points_eq hγ']

/-- Along a path run backwards the braid is the inverse one. -/
theorem IsMonodromyAlong.symm {a : Path x y} {b : ConfigBraidGroup n}
    (h : IsMonodromyAlong E a b) : IsMonodromyAlong E a.symm b⁻¹ := by
  obtain ⟨γ, hγ, rfl⟩ := h
  exact ⟨γ.symm, Set.ext fun p => Set.ext_iff.1 (points_eq hγ (σ p.2)) p.1, rfl⟩

/-- For a continuous family the braid along a loop is the value of the homomorphism. -/
theorem isMonodromyAlong_iff (E : C(X, UnorderedConfigurationSpace (Fin n) ℂ))
    (hx : E x = planeBase n) (a : Path x x) (b : ConfigBraidGroup n) :
    IsMonodromyAlong (fun x => points (E x)) a b ↔
      b = monodromy E hx (op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk a))) := by
  have h : IsMonodromyAlong (fun x => points (E x)) a
      (monodromy E hx (op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk a)))) :=
    ⟨(a.map E.continuous).cast hx.symm hx.symm, rfl,
      congrArg op (FundamentalGroup.mapOfEq_apply _ _ _)⟩
  exact ⟨fun h' => unique h' h, fun h' => h' ▸ h⟩

/-- A covering of `X` with `n` sheets inside `ℂ × X`, such as a surface braid over the complement of
its branch points, has exactly one braid monodromy: the homomorphism that sends the class of a loop
to the braid swept out by the fibres along it. -/
theorem existsUnique_monodromy_of_isCoveringMap {S : Set (ℂ × X)}
    (hS : IsCoveringMap fun p : S => p.1.2) (hn : ∀ y, {w | (w, y) ∈ S}.encard = n)
    (hx : {w | (w, x) ∈ S} = braidEnds n) :
    ∃! ρ : (FundamentalGroup X x)ᵐᵒᵖ →* ConfigBraidGroup n, ∀ a : Path x x,
      IsMonodromyAlong (fun y => {w | (w, y) ∈ S}) a
        (ρ (op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk a)))) := by
  obtain ⟨E, hE⟩ := exists_continuousMap_of_isCoveringMap hS hn
  have hbase : E x = planeBase n := points_injective ((hE x).trans hx)
  have h := fun a => (isMonodromyAlong_iff E hbase a _).2 rfl
  rw [funext hE] at h
  refine ⟨monodromy E hbase, h, fun ρ hρ => MonoidHom.ext fun b => ?_⟩
  induction b using MulOpposite.rec' with | _ b => ?_
  induction b using Path.Homotopic.Quotient.ind with | _ a => ?_
  exact unique (hρ a) (h a)

/-- The universal family, the points of the configurations themselves, has the identity as its
braid monodromy. -/
theorem monodromy_id (n : ℕ) :
    monodromy (ContinuousMap.id (UnorderedConfigurationSpace (Fin n) ℂ)) (x := planeBase n) rfl =
      MonoidHom.id _ := by
  refine MonoidHom.ext fun b => ?_
  induction b using MulOpposite.rec' with | _ b => ?_
  induction b using Path.Homotopic.Quotient.ind with | _ a => ?_
  exact ((isMonodromyAlong_iff (ContinuousMap.id _) rfl a _).1 ⟨a, rfl, rfl⟩).symm

/-- Around a simple branch point the braid is the positive half twist. -/
theorem squareRoots_unitCircle :
    IsMonodromyAlong squareRoots unitCircle (halfTwistClass (n := 2) 0) :=
  ⟨halfTwistLoop 0, loopGraph_halfTwistLoop, rfl⟩

/-- Around a simple branch point the braid is not the negative half twist. -/
theorem not_squareRoots_unitCircle :
    ¬ IsMonodromyAlong squareRoots unitCircle (halfTwistClass (n := 2) 0)⁻¹ := fun h =>
  halfTwistClass_ne_inv (unique squareRoots_unitCircle h)

/-- Over a branch point there is no braid. -/
theorem not_isMonodromyAlong_branchPoint (b : ConfigBraidGroup 2) :
    ¬ IsMonodromyAlong squareRoots (Path.refl (0 : ℂ)) b := by
  intro h
  obtain ⟨f, hf, hE⟩ := exists_strandFamily h
  have hm : ∀ i, f i 0 = 3 / 2 := fun i => by
    have : f i 0 ∈ squareRoots 0 := (hE 0).subset (Set.mem_range_self i)
    have h0 : (2 * f i 0 - 3) ^ 2 = 0 := this
    linear_combination (pow_eq_zero_iff two_ne_zero).1 h0 / 2
  exact zero_ne_one (hf.injective 0 ((hm 0).trans (hm 1).symm))

/-- A family of infinite sets has no braid. -/
theorem not_isMonodromyAlong_univ (b : ConfigBraidGroup 2) :
    ¬ IsMonodromyAlong (fun _ : ℂ => Set.univ) (Path.refl (0 : ℂ)) b := by
  intro h
  obtain ⟨f, -, hE⟩ := exists_strandFamily h
  exact Set.infinite_univ ((hE 0).symm ▸ Set.finite_range _)

end Published.Braid.MonodromyTest
