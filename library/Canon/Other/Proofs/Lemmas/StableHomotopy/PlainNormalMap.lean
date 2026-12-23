import Canon.Other.Proofs.Lemmas.StableHomotopy.CanonicalSplitting
import Canon.Other.Proofs.Lemmas.StableHomotopy.PlainExtended
import Canon.Other.Proofs.Lemmas.StableHomotopy.SphereTarget
import Canon.Other.Proofs.Lemmas.StableHomotopy.StableSpanColimit

/-!
# The plain elements that fix one coordinate

For a set `T` with one coordinate `c` more than `S`, the elements of `H(T)` that fix `c` form a
copy of `H(S)`, and their spectrum receives that of `H(S)` by a stable equivalence. With another
coordinate this follows from the extended groups through a splitting at it; if `c` is the only
coordinate one element that reverses it is needed.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory Topology

namespace StableSymmetryType

variable (P : StableSymmetryType) {S T : Finset ℕ}

/-- The group `H(T)` with the elements that fix the coordinate `c`. -/
abbrev plainNormalDatum (T : Finset ℕ) (c : T) : ThomDatum T where
  K := P.pullback T
  ρ := P.pullbackRho T
  continuous_ρ := P.continuous_pullbackRho T
  N :=
    { carrier := {g | ∀ j, (P.pullbackRho T g).1 c j = if c = j then 1 else 0}
      mul_mem' := fun {x y} hx hy j => by
        change ∀ j, _ = _ at hx hy
        simp [Matrix.mul_apply, hx, hy]
      one_mem' := fun j => by simp [Matrix.one_apply]
      inv_mem' := fun {x} hx j => by
        rw [map_inv]
        exact ThomDatum.SphereFibration.column_of_row hx j }
  isClosed_N := by
    change IsClosed {g : P.pullback T | ∀ j, (P.pullbackRho T g).1 c j = if c = j then 1 else 0}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_eq
      (((P.continuous_matrix (bound T)).comp continuous_subtype_val).matrix_elem
        ⟨c, lt_bound c.2⟩ ⟨j, lt_bound j.2⟩) continuous_const

/-- The inclusion of `H(S)` among the elements of `H(T)` fixing a coordinate outside `S`. -/
abbrev plainNormalMap (h : S ⊆ T) {c : T} (hc : (c : ℕ) ∉ S) :
    (P.plainDatum S).Map (P.plainNormalDatum T c) where
  coord := coordIncl h
  hom := P.pullbackMap h
  continuous_hom := P.continuous_pullbackMap h
  mem_N g _ j := (P.extendsMatrix_pullbackMap h g).2 c j
    (Or.inl fun hh => hc ((mem_range_coordIncl h).1 hh))
  extendsMatrix g := P.extendsMatrix_pullbackMap h g

variable {a : ℕ}

/-- The elements that fix `c`, among the extended ones. -/
abbrev plainNormalExtended (hT : Disjoint T (auxiliary a)) (c : T) :
    (P.plainNormalDatum T c).Map (P.normalDatum T a hT c) where
  coord := Function.Embedding.refl _
  hom := P.toExtended T a hT
  continuous_hom := P.continuous_toExtended T a hT
  mem_N g hg := ⟨P.sign_toExtended T a hT g, fun j => by
    rw [P.coe_extendedRho_toExtended]
    exact hg j⟩
  extendsMatrix g := ⟨fun i j => congrFun (congrFun
    (P.coe_extendedRho_toExtended T a hT g) i) j, fun _ _ h => absurd h (by simp)⟩

theorem stableEquivalences_plainNormalExtended (hT : Disjoint T (auxiliary a)) {s : ℕ}
    (hsT : s ∈ T) (c : T) :
    stableEquivalences (P.plainNormalExtended hT c).spectrumMap := by
  obtain ⟨k, hk⟩ := P.sign_surjective hT hsT (-1)
  let f : ℤˣ → P.extended T a := fun e => if e = 1 then 1 else k⁻¹
  let τ : P.extended T a → P.extended T a := fun y => y * f (P.sign T a y)
  have hτ : ∀ y, P.sign T a (τ y) = 1 := fun y => by
    rcases Int.units_eq_one_or (P.sign T a y) with h | h <;>
      simp [τ, f, h, hk, show (-1 : ℤˣ) ≠ 1 by decide]
  have hc : Continuous τ := continuous_id.mul ((continuous_of_discreteTopology (f := f)).comp
    (continuous_fst.comp continuous_subtype_val))
  have hi : IsEmbedding (P.toExtended T a hT) :=
    ((P.continuous_toExtended T a hT).isClosedEmbedding (P.toExtended_injective hT)).isEmbedding
  choose r hr using fun y => P.exists_toExtended_eq hT (τ y) (hτ y)
  refine (P.plainNormalExtended hT c).stableEquivalences_spectrumMap (fun _ => rfl)
    ⟨r, hi.continuous_iff.2 (hc.congr fun y => (hr y).symm)⟩ (fun n _ y => ?_) fun y hy => ?_
  · refine P.toExtended_injective hT ((hr _).trans ?_)
    simp only [map_mul, ContinuousMap.coe_mk, hr]
    simp [τ, sign_toExtended, mul_assoc]
  · obtain ⟨g, rfl⟩ := P.exists_toExtended_eq hT y hy.1
    refine ⟨g, fun j => ?_, rfl⟩
    rw [← P.coe_extendedRho_toExtended T a hT g]
    exact hy.2 j

/-- If the only coordinate can be reversed, the elements that fix it have the same spectrum as
those of no coordinate. -/
theorem stableEquivalences_plainNormalMap_of_flip (h : S ⊆ T) {c : T}
    (hc : ∀ x : T, (x : ℕ) ∉ S ↔ x = c) (hone : ∀ x : T, x = c) {u : P.pullback T}
    (hu : (P.pullbackRho T u).1 c c = -1) :
    stableEquivalences (P.plainNormalMap h ((hc c).2 rfl)).spectrumMap := by
  let i := P.pullbackMap h
  let M : ThomDatum T :=
    { K := P.pullback S
      ρ := (P.pullbackRho T).comp i
      continuous_ρ := (P.continuous_pullbackRho T).comp (P.continuous_pullbackMap h)
      N := ⊤
      isClosed_N := isClosed_univ }
  let F₁ : (P.plainDatum S).Map M :=
    { coord := coordIncl h
      hom := MonoidHom.id _
      continuous_hom := continuous_id
      mem_N := fun g hg => hg
      extendsMatrix := fun g => P.extendsMatrix_pullbackMap h g }
  let C : M.Contraction (P.plainDatum S) :=
    { coord := coordIncl h
      special := c
      coord_ne := fun x e => (hc (coordIncl h x)).2 e x.2
      exists_coord := fun y hy =>
        ⟨⟨y, not_not.1 fun hn => hy ((hc y).1 hn)⟩, Subtype.ext rfl⟩
      hom := MonoidHom.id _
      continuous_hom := continuous_id
      mem_N := fun g hg => hg
      extendsMatrix := fun g _ => P.extendsMatrix_pullbackMap h g }
  let J : C.Section :=
    { hom := MonoidHom.id _
      continuous_hom := continuous_id
      hom_hom := fun _ => rfl
      mem_N := fun g hg => hg
      hom_hom_of_mem := fun _ _ => rfl }
  let F₂ : M.Map (P.plainNormalDatum T c) :=
    { coord := Function.Embedding.refl _
      hom := i
      continuous_hom := P.continuous_pullbackMap h
      mem_N := fun g _ => (P.plainNormalMap h ((hc c).2 rfl)).mem_N g trivial
      extendsMatrix := fun g => ⟨fun _ _ => rfl, fun x y e => absurd e (by simp)⟩ }
  let row : P.pullback T → ℝ := fun g => (P.pullbackRho T g).1 c c
  have hrow : Continuous row :=
    ((P.continuous_matrix (bound T)).comp continuous_subtype_val).matrix_elem
      ⟨c, lt_bound c.2⟩ ⟨c, lt_bound c.2⟩
  have hmul : ∀ x y, row (x * y) = row x * row y := fun x y => by
    simp only [row, map_mul, Submonoid.coe_mul, Matrix.mul_apply]
    exact Finset.sum_eq_single c (fun b _ hb => absurd (hone b) hb)
      fun hb => absurd (Finset.mem_univ c) hb
  have hsq : ∀ x, row x = 1 ∨ row x = -1 := fun x => by
    have e := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff T ℝ).1
      (P.pullbackRho T x).2) c) c
    rw [Matrix.mul_apply, Finset.sum_eq_single c (fun b _ hb => absurd (hone b) hb)
      fun hb => absurd (Finset.mem_univ c) hb] at e
    simp only [Matrix.transpose_apply, Matrix.one_apply, if_true] at e
    exact mul_self_eq_one_iff.1 e
  let fix : P.pullback T → P.pullback T := fun g => if 0 ≤ row g then g else g * u
  have hfix : Continuous fix := by
    refine continuous_if_le continuous_const hrow continuous_id.continuousOn
      (continuous_id.mul continuous_const).continuousOn fun g hg => ?_
    rcases hsq g with e | e <;> rw [e] at hg <;> norm_num at hg
  have hfix₁ : ∀ g, ∃ m, i m = fix g := fun g => by
    refine P.exists_pullbackMap_eq_of_rows h _ fun x y hx => ?_
    rw [(hc x).1 hx, hone y, if_pos rfl]
    change row (fix g) = 1
    have hu' : row u = -1 := hu
    rcases hsq g with e | e
    · simp only [fix, e, zero_le_one, if_true]
    · simp only [fix, e, show ¬((0 : ℝ) ≤ -1) by norm_num, if_false, hmul, hu']
      norm_num
  choose r hr using hfix₁
  have hi : IsEmbedding i :=
    ((P.continuous_pullbackMap h).isClosedEmbedding (P.pullbackMap_injective h)).isEmbedding
  have h₂ : stableEquivalences F₂.spectrumMap :=
    F₂.stableEquivalences_spectrumMap (fun _ => rfl)
      ⟨r, hi.continuous_iff.2 (hfix.congr fun g => (hr g).symm)⟩
      (fun n _ g => P.pullbackMap_injective h (by
        have hn : row (i n) = 1 := by
          change (P.pullbackRho T (i n)).1 c c = 1
          simpa using (P.plainNormalMap h ((hc c).2 rfl)).mem_N n trivial c
        refine (hr _).trans ?_
        rw [map_mul]
        change fix (i n * g) = i n * i (r g)
        rw [hr]
        simp only [fix, hmul, hn, one_mul]
        split_ifs <;> simp [mul_assoc]))
      fun g hg => (P.exists_pullbackMap_eq_of_rows h g fun x y hx => by
        rw [(hc x).1 hx]
        exact hg y).imp fun m hm => ⟨trivial, hm⟩
  have h₁ : stableEquivalences F₁.spectrumMap :=
    F₁.stableEquivalences_spectrumMap_of_section (fun _ => rfl) (fun _ => rfl) J
  intro k
  rw [← F₁.spectrumMap_comp F₂ (P.plainNormalMap h ((hc c).2 rfl)) (fun _ => rfl) fun _ => rfl,
    Spectrum.stableHomotopyMap_comp]
  exact (h₂ k).comp (h₁ k)

/-- The spectrum of `H(S)` is that of the elements of `H(T)` fixing the coordinate `c`, if there
is another coordinate or an element that reverses `c`. -/
theorem stableEquivalences_plainNormalMap (hT : Disjoint T (auxiliary a)) (h : S ⊆ T) {c : T}
    (hc : ∀ x : T, (x : ℕ) ∉ S ↔ x = c)
    (hrow : S.Nonempty ∨ ∃ u, (P.pullbackRho T u).1 c c = -1) :
    stableEquivalences (P.plainNormalMap h ((hc c).2 rfl)).spectrumMap := by
  by_cases hne : S.Nonempty
  · obtain ⟨s, hsS⟩ := hne
    have hS : Disjoint S (auxiliary a) := Finset.disjoint_of_subset_left h hT
    have hs : Disjoint {s} (auxiliary a) :=
      Finset.disjoint_of_subset_left (Finset.singleton_subset_iff.2 hsS) hS
    obtain ⟨τ⟩ := P.nonempty_splitting s a hs
    let H : (P.plainDatum S).Map (P.normalDatum T a hT c) :=
      { coord := coordIncl h
        hom := (P.toExtended T a hT).comp (P.pullbackMap h)
        continuous_hom := (P.continuous_toExtended T a hT).comp (P.continuous_pullbackMap h)
        mem_N := fun g hg => (P.plainNormalExtended hT c).mem_N _
          ((P.plainNormalMap h ((hc c).2 rfl)).mem_N g hg)
        extendsMatrix := fun g => by
          have e := P.extendsMatrix_pullbackMap h g
          rw [← P.coe_extendedRho_toExtended T a hT (P.pullbackMap h g)] at e
          exact e }
    have e₁ := (plainExtended (P := P) hS).spectrumMap_comp (P.normalMap hS hT h ((hc c).2 rfl)) H
      (fun _ => rfl) fun g => (P.extendedMap_toExtended a h hS hT g).symm
    have e₂ := (P.plainNormalMap h ((hc c).2 rfl)).spectrumMap_comp (P.plainNormalExtended hT c) H
      (fun _ => rfl) fun _ => rfl
    intro k
    have hF := (τ.stableEquivalences_normalMap hS hT hsS h hc k).comp
      (stableEquivalences_plainExtended (P := P) hS hsS k)
    rw [← Spectrum.stableHomotopyMap_comp, e₁.trans e₂.symm, Spectrum.stableHomotopyMap_comp] at hF
    exact (P.stableEquivalences_plainNormalExtended hT (h hsS) c k).of_comp_iff' _ |>.1 hF
  · obtain ⟨u, hu⟩ := hrow.resolve_left hne
    refine P.stableEquivalences_plainNormalMap_of_flip h hc (fun x => (hc x).1 fun hx => ?_) hu
    exact hne ⟨x, hx⟩

end StableSymmetryType

end StableHomotopy

end Canon

end
