import Canon.Topology.Category.DeltaGenerated.Quillen.Box

universe u

namespace DeltaGeneratedQuillen

open Topology unitInterval

section Compression

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Every square from `∂Iⁿ → Iⁿ` to `p` has a filler: a map `Iⁿ → X` with the given boundary
over the given map `Iⁿ → Y`. -/
def HasCubeLifts (p : C(X, Y)) : Prop :=
  ∀ (n : ℕ) (f : C(Cube.boundary (Fin n), X)) (F : C(I^(Fin n), Y)),
    (∀ b : Cube.boundary (Fin n), F b = p (f b)) →
      ∃ L : C(I^(Fin n), X), (∀ b : Cube.boundary (Fin n), L b = f b) ∧ p.comp L = F

/-- The compression property of `p` at dimension `n`: every square from `∂Iⁿ → Iⁿ` to `p` has a
filler up to a homotopy rel `∂Iⁿ` (its class in the relative `πₙ` of `p` vanishes). -/
def IsCompressingAt (p : C(X, Y)) (n : ℕ) : Prop :=
  ∀ (f : C(Cube.boundary (Fin n), X)) (F : C(I^(Fin n), Y)),
    (∀ b : Cube.boundary (Fin n), F b = p (f b)) →
      ∃ L : C(I^(Fin n), X), (∀ b : Cube.boundary (Fin n), L b = f b) ∧
        (p.comp L).HomotopicRel F (Cube.boundary (Fin n))

/-- The compression property of `p` in every dimension. -/
def IsCompressing (p : C(X, Y)) : Prop := ∀ n : ℕ, IsCompressingAt p n

/-- For a Serre fibration, compression gives fillers: the filler up to homotopy rel `∂Iⁿ` is
corrected by lifting the homotopy with the open box. -/
theorem hasCubeLifts_of_isCompressing {p : C(X, Y)} (hp : IsSerreFibration p)
    (hc : IsCompressing p) : HasCubeLifts p := by
  intro n f F h
  obtain ⟨L, hL, ⟨K⟩⟩ := hc n f F h
  obtain ⟨L', hL', hpL'⟩ := exists_lift_of_homotopyRel hp n L F K
  exact ⟨L', fun b => (hL' b b.2).trans (hL b), hpL'⟩

/-- Fillers give compression (the constant homotopy), for any map. -/
theorem isCompressing_of_hasCubeLifts {p : C(X, Y)} (h : HasCubeLifts p) : IsCompressing p := by
  intro n f F hF
  obtain ⟨L, hL, hpL⟩ := h n f F hF
  refine ⟨L, hL, ?_⟩
  rw [hpL]
  exact ⟨ContinuousMap.HomotopyRel.refl F _⟩

/-- The point of `I⁰`. -/
def cubePt0 : I^(Fin 0) := fun i => i.elim0

/-- Compression at `n = 0` from surjectivity on `π₀`: the filler is a point over the component,
the homotopy a path. -/
theorem isCompressingAt_zero {p : C(X, Y)} (hp : Function.Surjective (pi0Map p)) :
    IsCompressingAt p 0 := by
  intro f F _
  obtain ⟨a, ha⟩ := hp (ZerothHomotopy.mk (F cubePt0))
  obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective a
  obtain ⟨γ⟩ : Joined (p x) (F cubePt0) := Quotient.exact ha
  refine ⟨ContinuousMap.const _ x, fun b => isEmptyElim b, ⟨?_⟩⟩
  exact
    { toFun := fun q => γ q.1
      continuous_toFun := γ.continuous.comp continuous_fst
      map_zero_left := fun _ => γ.source
      map_one_left := fun c => by
        rw [Subsingleton.elim c cubePt0]
        exact γ.target
      prop' := fun _ c hc => isEmptyElim (⟨c, hc⟩ : Cube.boundary (Fin 0)) }

/-- Compression at `n = 0` gives surjectivity on `π₀`. -/
theorem surjective_pi0Map_of_isCompressingAt_zero {p : C(X, Y)} (hc : IsCompressingAt p 0) :
    Function.Surjective (pi0Map p) := by
  intro b
  obtain ⟨y, rfl⟩ := ZerothHomotopy.mk_surjective b
  obtain ⟨L, -, ⟨K⟩⟩ := hc ⟨fun b => isEmptyElim b, continuous_of_discreteTopology⟩
    (ContinuousMap.const _ y) (fun b => isEmptyElim b)
  refine ⟨ZerothHomotopy.mk (L cubePt0), ZerothHomotopy.sound ?_⟩
  exact
    { toFun := fun t => K (t, cubePt0)
      continuous_toFun := K.continuous.comp (continuous_id.prodMk continuous_const)
      source' := K.apply_zero cubePt0
      target' := K.apply_one cubePt0 }

/-- Compression at `n = 0` is surjectivity on `π₀`. -/
theorem isCompressingAt_zero_iff (p : C(X, Y)) :
    IsCompressingAt p 0 ↔ Function.Surjective (pi0Map p) :=
  ⟨surjective_pi0Map_of_isCompressingAt_zero, isCompressingAt_zero⟩

end Compression

end DeltaGeneratedQuillen
