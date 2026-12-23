import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Matrix.Normed

/-!
# Symmetry types and their stabilisation

A stable symmetry type is a compatible family of compact Lie groups over all `O(m)`, with images
containing `SO(m)`, in which every square is a pullback. It determines a group over the orthogonal
group of each finite set of coordinates and the extension of that group by a reflection.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open Matrix

/-- The orthogonal group of `m` coordinates. -/
abbrev orthogonal (m : ℕ) : Submonoid (Matrix (Fin m) (Fin m) ℝ) :=
  Matrix.orthogonalGroup (Fin m) ℝ

/-- A compact Lie group: a compact Hausdorff topological group with an injective continuous
homomorphism into some orthogonal group.


-/
structure IsCompactLieGroup (G : Type) [Group G] [TopologicalSpace G] : Prop where
  /-- The group is compact. -/
  compactSpace : CompactSpace G
  /-- The group is Hausdorff. -/
  t2Space : T2Space G
  /-- Multiplication and inversion are continuous. -/
  isTopologicalGroup : IsTopologicalGroup G
  /-- There is a faithful continuous orthogonal representation. -/
  exists_faithful : ∃ (N : ℕ) (φ : G →* orthogonal N), Continuous φ ∧ Function.Injective φ

/-- A square matrix that agrees with the identity outside a set of coordinates. -/
def SupportedOn {l : ℕ} (S : Set ℕ) (A : Matrix (Fin l) (Fin l) ℝ) : Prop :=
  ∀ i j : Fin l, ((i : ℕ) ∉ S ∨ (j : ℕ) ∉ S) → A i j = if i = j then 1 else 0

/-- The matrix of `l` coordinates that is `A` on the first `m` and the identity on the others. -/
def extendMatrix {m l : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin l) (Fin l) ℝ :=
  fun i j => if h : (i : ℕ) < m ∧ (j : ℕ) < m then A ⟨i, h.1⟩ ⟨j, h.2⟩
    else if i = j then 1 else 0

/-- A stable symmetry type: compact Lie groups over every `O(m)`, with images containing `SO(m)`,
and homomorphisms over the inclusions `A ↦ A ⊕ 1` making every square a pullback.


-/
structure StableSymmetryType where
  /-- The group over `O(m)`. -/
  G : ℕ → Type
  [group : ∀ m, Group (G m)]
  [topologicalSpace : ∀ m, TopologicalSpace (G m)]
  isCompactLie : ∀ m, IsCompactLieGroup (G m)
  /-- The homomorphisms to the orthogonal groups. -/
  ρ : ∀ m, G m →* Matrix.orthogonalGroup (Fin m) ℝ
  continuous_ρ : ∀ m, Continuous (ρ m)
  specialOrthogonal_le_range :
    ∀ m (A : orthogonal m), (A : Matrix (Fin m) (Fin m) ℝ).det = 1 → ∃ g, ρ m g = A
  /-- The stabilisation homomorphisms. -/
  incl : ∀ {m l}, m ≤ l → G m →* G l
  continuous_incl : ∀ {m l} (h : m ≤ l), Continuous (incl h)
  incl_refl : ∀ m g, incl (le_refl m) g = g
  incl_trans : ∀ {m l k} (h : m ≤ l) (h' : l ≤ k) g, incl h' (incl h g) = incl (h.trans h') g
  ρ_incl : ∀ {m l} (h : m ≤ l) g,
    (ρ l (incl h g) : Matrix (Fin l) (Fin l) ℝ) = extendMatrix (ρ m g : Matrix (Fin m) (Fin m) ℝ)
  incl_injective : ∀ {m l} (h : m ≤ l), Function.Injective (incl h)
  exists_incl_eq : ∀ {m l} (h : m ≤ l) (x : G l),
    SupportedOn {i | i < m} (ρ l x : Matrix (Fin l) (Fin l) ℝ) → ∃ g, incl h g = x

instance (P : StableSymmetryType) (m : ℕ) : Group (P.G m) := P.group m
instance (P : StableSymmetryType) (m : ℕ) : TopologicalSpace (P.G m) := P.topologicalSpace m

namespace StableSymmetryType

variable (P : StableSymmetryType) {l : ℕ}

instance (m : ℕ) : CompactSpace (P.G m) := (P.isCompactLie m).compactSpace
instance (m : ℕ) : T2Space (P.G m) := (P.isCompactLie m).t2Space
instance (m : ℕ) : IsTopologicalGroup (P.G m) := (P.isCompactLie m).isTopologicalGroup

/-- The matrix of an element of the stable group over `O(l)`. -/
abbrev matrix (l : ℕ) (g : P.G l) : Matrix (Fin l) (Fin l) ℝ := (P.ρ l g).1

/-- One more than the largest element of a finite set of coordinates. -/
def bound (S : Finset ℕ) : ℕ := S.sup (· + 1)

theorem lt_bound {S : Finset ℕ} {i : ℕ} (hi : i ∈ S) : i < bound S :=
  Finset.le_sup (f := (· + 1)) hi

theorem bound_mono {S T : Finset ℕ} (h : S ⊆ T) : bound S ≤ bound T := Finset.sup_mono h

theorem supportedOn_mul {S : Set ℕ} {A B : Matrix (Fin l) (Fin l) ℝ} (hA : SupportedOn S A)
    (hB : SupportedOn S B) : SupportedOn S (A * B) := by
  intro i j h
  rw [Matrix.mul_apply]
  rcases h with hi | hj
  · simp_rw [hA i _ (Or.inl hi), ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    exact hB i j (Or.inl hi)
  · simp_rw [fun k => hB k j (Or.inr hj), mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    exact hA i j (Or.inr hj)

theorem coe_ρ_inv (g : P.G l) :
    P.matrix l g⁻¹ = (P.matrix l g)ᵀ := by
  unfold matrix
  rw [map_inv]
  rfl

@[simp]
theorem matrix_mul (g h : P.G l) : P.matrix l (g * h) = P.matrix l g * P.matrix l h := by
  simp [matrix]

@[simp]
theorem matrix_one : P.matrix l 1 = 1 := by simp [matrix]

theorem matrix_incl {m : ℕ} (h : m ≤ l) (g : P.G m) :
    P.matrix l (P.incl h g) = extendMatrix (P.matrix m g) := P.ρ_incl h g

theorem ρ_mul_transpose (g : P.G l) :
    (P.matrix l g) * (P.matrix l g)ᵀ = 1 :=
  (Matrix.mem_orthogonalGroup_iff (Fin l) ℝ).1 (P.ρ l g).2

/-- The elements of the group over `O(l)` acting only on the coordinates in `S`. -/
def subgroupOn (S : Finset ℕ) (l : ℕ) : Subgroup (P.G l) where
  carrier := {g | SupportedOn S (P.matrix l g)}
  mul_mem' {a b} ha hb := by simpa using supportedOn_mul ha hb
  one_mem' i j _ := by simp [Matrix.one_apply]
  inv_mem' {a} ha i j h := by
    rw [P.coe_ρ_inv a, Matrix.transpose_apply, ha j i h.symm]
    simp [eq_comm]

/-- The pullback `H(S)` of the stable group to the orthogonal group of a finite set of
coordinates, inside the least level containing `S`; for `S = {0, …, n - 1}` it is all of `G n`.

-/
def pullback (S : Finset ℕ) : Subgroup (P.G (bound S)) := P.subgroupOn S (bound S)

theorem supportedOn_incl {m : ℕ} {S T : Set ℕ} (hST : S ⊆ T) (h : m ≤ l) {g : P.G m}
    (hg : SupportedOn S (P.matrix m g)) :
    SupportedOn T (P.matrix l (P.incl h g)) := by
  intro i j hij
  simp only [matrix_incl, extendMatrix]
  by_cases hm : (i : ℕ) < m ∧ (j : ℕ) < m
  · have hij' : (i : ℕ) ∉ S ∨ (j : ℕ) ∉ S :=
      hij.elim (fun hi => Or.inl fun hs => hi (hST hs)) fun hj => Or.inr fun hs => hj (hST hs)
    rw [dif_pos hm, hg _ _ hij']
    simp [Fin.ext_iff]
  · rw [dif_neg hm]

/-- An element of `H(S)` acts only on the coordinates in `S`. -/
theorem supportedOn_of_mem_pullback {S : Finset ℕ} {g : P.G (bound S)} (hg : g ∈ P.pullback S) :
    SupportedOn (S : Set ℕ) (P.matrix (bound S) g) := hg

/-- For `S ⊆ T` stabilisation carries `H(S)` into `H(T)`. -/
theorem incl_mem_pullback {S T : Finset ℕ} (h : S ⊆ T) {g : P.G (bound S)}
    (hg : g ∈ P.pullback S) : P.incl (bound_mono h) g ∈ P.pullback T :=
  P.supportedOn_incl (by exact_mod_cast h) _ hg

/-- The inclusion `H(S) → H(T)` for `S ⊆ T`. -/
def pullbackMap {S T : Finset ℕ} (h : S ⊆ T) : P.pullback S →* P.pullback T where
  toFun g := ⟨P.incl (bound_mono h) g, P.incl_mem_pullback h g.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ _ _)

/-- A matrix restricted to a finite set of coordinates. -/
def restrictMatrix (S : Finset ℕ) (hl : bound S ≤ l) (A : Matrix (Fin l) (Fin l) ℝ) :
    Matrix S S ℝ :=
  A.submatrix (fun i => ⟨i, (lt_bound i.2).trans_le hl⟩) (fun i => ⟨i, (lt_bound i.2).trans_le hl⟩)

theorem restrictMatrix_one (S : Finset ℕ) (hl : bound S ≤ l) :
    restrictMatrix S hl (1 : Matrix (Fin l) (Fin l) ℝ) = 1 :=
  Matrix.submatrix_one _ fun i j h => Subtype.ext (Fin.mk.inj h)

theorem restrictMatrix_mul {S : Finset ℕ} (hl : bound S ≤ l) {A B : Matrix (Fin l) (Fin l) ℝ}
    (hA : ∀ i j : Fin l, (i : ℕ) ∈ S → (j : ℕ) ∉ S → A i j = 0) :
    restrictMatrix S hl (A * B) = restrictMatrix S hl A * restrictMatrix S hl B := by
  ext i j
  simp only [restrictMatrix, Matrix.submatrix_apply, Matrix.mul_apply]
  symm
  refine Finset.sum_bij_ne_zero (fun k _ _ => (⟨k, (lt_bound k.2).trans_le hl⟩ : Fin l))
    (fun _ _ _ => Finset.mem_univ _) (fun a _ _ b _ _ h => Subtype.ext (Fin.mk.inj h))
    (fun k _ hk => ⟨⟨k, ?_⟩, Finset.mem_univ _, hk, rfl⟩) (fun _ _ _ => rfl)
  by_contra hk'
  exact hk (by rw [hA _ k i.2 hk', zero_mul])

theorem restrictMatrix_mem {S : Finset ℕ} (hl : bound S ≤ l) {A : Matrix (Fin l) (Fin l) ℝ}
    (hA : A * Aᵀ = 1) (h : ∀ i j : Fin l, (i : ℕ) ∈ S → (j : ℕ) ∉ S → A i j = 0) :
    restrictMatrix S hl A ∈ Matrix.orthogonalGroup S ℝ := by
  refine (Matrix.mem_orthogonalGroup_iff (↥S) ℝ).2 ?_
  have : (restrictMatrix S hl A)ᵀ = restrictMatrix S hl Aᵀ := rfl
  rw [this, ← restrictMatrix_mul hl h, hA, restrictMatrix_one]

theorem pullback_apply_eq_zero {S : Finset ℕ} (g : P.pullback S) (i j : Fin (bound S))
    (hi : (i : ℕ) ∈ S) (hj : (j : ℕ) ∉ S) : (P.matrix _ (g : P.G (bound S))) i j = 0 :=
  (P.supportedOn_of_mem_pullback g.2 i j (Or.inr hj)).trans (if_neg fun e => hj (by rwa [← e]))

/-- The homomorphism `H(S) → O(S)`. -/
def pullbackRho (S : Finset ℕ) : P.pullback S →* Matrix.orthogonalGroup S ℝ where
  toFun g := ⟨restrictMatrix S le_rfl (P.matrix _ (g : P.G (bound S))),
    restrictMatrix_mem le_rfl (P.ρ_mul_transpose _) (P.pullback_apply_eq_zero g)⟩
  map_one' := Subtype.ext (by simpa using restrictMatrix_one (l := bound S) S le_rfl)
  map_mul' a b := Subtype.ext (by
    simpa using restrictMatrix_mul le_rfl (P.pullback_apply_eq_zero a))

/-- The three auxiliary coordinates starting at `a`. -/
def auxiliary (a : ℕ) : Finset ℕ := {a, a + 1, a + 2}

theorem column_eq {A : Matrix (Fin l) (Fin l) ℝ} (hA : A * Aᵀ = 1) {ε : ℤˣ} {k : Fin l}
    (h : ∀ j, A k j = if k = j then ((ε : ℤ) : ℝ) else 0) (i : Fin l) :
    A i k = if i = k then ((ε : ℤ) : ℝ) else 0 := by
  have e := congrFun (congrFun hA i) k
  have hε : ((ε : ℤ) : ℝ) * ((ε : ℤ) : ℝ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
  simp only [Matrix.mul_apply, Matrix.transpose_apply, h, Matrix.one_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true] at e
  calc A i k = A i k * ((ε : ℤ) : ℝ) * ((ε : ℤ) : ℝ) := by rw [mul_assoc, hε, mul_one]
    _ = _ := by rw [e]; split_ifs <;> simp

/-- The extended symmetry group `Ĥ(S)` of a set of coordinates, with auxiliary coordinates
`a, a + 1, a + 2`: the pairs of a sign `ε` and an element of the stable group acting by `ε` on the
auxiliary coordinates and by the identity outside them and `S`. When `S` is disjoint from the
auxiliary coordinates it is the pullback of the stable group along `(ε, A) ↦ A ⊕ ε · 1`, and the
kernel of the sign is a copy of `H(S)`.


-/
def extended (S : Finset ℕ) (a : ℕ) : Subgroup (ℤˣ × P.G (bound (S ∪ auxiliary a))) where
  carrier := {p | p.2 ∈ P.pullback (S ∪ auxiliary a) ∧
    ∀ k : Fin (bound (S ∪ auxiliary a)), (k : ℕ) ∈ auxiliary a →
      ∀ j, (P.matrix _ p.2) k j = if k = j then (((p.1 : ℤˣ) : ℤ) : ℝ) else 0}
  mul_mem' {x y} hx hy := by
    refine ⟨mul_mem hx.1 hy.1, fun k hk j => ?_⟩
    simp only [Prod.snd_mul, matrix_mul, Matrix.mul_apply, hx.2 k hk, ite_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, hy.2 k hk j]
    split_ifs <;> simp
  one_mem' := ⟨one_mem _, fun k _ j => by simp [Matrix.one_apply]⟩
  inv_mem' {x} hx := by
    refine ⟨inv_mem hx.1, fun k hk j => ?_⟩
    rw [Prod.snd_inv, P.coe_ρ_inv, Matrix.transpose_apply,
      column_eq (P.ρ_mul_transpose _) (hx.2 k hk) j, Prod.fst_inv, Int.units_inv_eq_self]
    simp [eq_comm]

/-- The sign `Ĥ(S) → {±1}`. -/
def sign (S : Finset ℕ) (a : ℕ) : P.extended S a →* ℤˣ :=
  (MonoidHom.fst _ _).comp (P.extended S a).subtype

theorem extended_apply_eq_zero {S : Finset ℕ} {a : ℕ} (hS : Disjoint S (auxiliary a))
    (g : P.extended S a) (i j : Fin (bound (S ∪ auxiliary a))) (hi : (i : ℕ) ∈ S)
    (hj : (j : ℕ) ∉ S) : (P.matrix _ g.1.2) i j = 0 := by
  by_cases hj' : (j : ℕ) ∈ auxiliary a
  · rw [column_eq (P.ρ_mul_transpose _) (g.2.2 j hj') i, if_neg]
    exact fun e => Finset.disjoint_left.1 hS hi (by rwa [e])
  · rw [P.supportedOn_of_mem_pullback g.2.1 i j (Or.inr (by simp [hj, hj'])), if_neg]
    exact fun e => hj (by rwa [← e])

/-- The homomorphism `Ĥ(S) → O(S)`: the block on `S`. -/
def extendedRho (S : Finset ℕ) (a : ℕ) (hS : Disjoint S (auxiliary a)) :
    P.extended S a →* Matrix.orthogonalGroup S ℝ where
  toFun g := ⟨restrictMatrix S (bound_mono Finset.subset_union_left) (P.matrix _ g.1.2),
    restrictMatrix_mem _ (P.ρ_mul_transpose _) (P.extended_apply_eq_zero hS g)⟩
  map_one' := Subtype.ext (by
    simpa using restrictMatrix_one (l := bound (S ∪ auxiliary a)) S
      (bound_mono Finset.subset_union_left))
  map_mul' x y := Subtype.ext (by
    simpa using restrictMatrix_mul (bound_mono Finset.subset_union_left)
      (P.extended_apply_eq_zero hS x))

/-- The inclusion `H(S) → Ĥ(S)` as the elements of sign one. -/
def toExtended (S : Finset ℕ) (a : ℕ) (hS : Disjoint S (auxiliary a)) :
    P.pullback S →* P.extended S a where
  toFun g := ⟨(1, (P.pullbackMap (T := S ∪ auxiliary a) Finset.subset_union_left g).1),
    (P.pullbackMap Finset.subset_union_left g).2, fun k hk j => by
      have h := P.supportedOn_incl (Set.Subset.refl _)
        (bound_mono (Finset.subset_union_left (s₁ := S) (s₂ := auxiliary a)))
        (P.supportedOn_of_mem_pullback g.2) k j
        (Or.inl fun hs => Finset.disjoint_right.1 hS hk hs)
      simpa [pullbackMap] using h⟩
  map_one' := Subtype.ext (Prod.ext rfl (by simp))
  map_mul' x y := Subtype.ext (Prod.ext (one_mul 1).symm (by simp))

/-- The inclusion `Ĥ(S) → Ĥ(T)` for `S ⊆ T`, with the same auxiliary coordinates. -/
def extendedMap {S T : Finset ℕ} (a : ℕ) (h : S ⊆ T) : P.extended S a →* P.extended T a where
  toFun g := ⟨(g.1.1, P.incl (bound_mono (Finset.union_subset_union_left h)) g.1.2),
    P.incl_mem_pullback (Finset.union_subset_union_left h) g.2.1,
    fun k hk j => by
      have hk' : (k : ℕ) < bound (S ∪ auxiliary a) := lt_bound (Finset.mem_union_right _ hk)
      simp only [matrix_incl, extendMatrix]
      by_cases hm : (k : ℕ) < bound (S ∪ auxiliary a) ∧ (j : ℕ) < bound (S ∪ auxiliary a)
      · rw [dif_pos hm]
        simpa [Fin.ext_iff] using g.2.2 ⟨k, hm.1⟩ hk ⟨j, hm.2⟩
      · have he : k ≠ j := fun e => hm ⟨hk', e ▸ hk'⟩
        rw [dif_neg hm, if_neg he, if_neg he]⟩
  map_one' := Subtype.ext (Prod.ext rfl (map_one _))
  map_mul' x y := Subtype.ext (Prod.ext rfl (map_mul _ _ _))

/-- A matrix rotating the coordinate `i` to the coordinate `j` and `j` to `-i`. -/
def quarterTurn (i j : ℕ) : Matrix (Fin l) (Fin l) ℝ := fun r c =>
  if (c : ℕ) = i then (if (r : ℕ) = j then 1 else 0)
  else if (c : ℕ) = j then (if (r : ℕ) = i then -1 else 0) else if r = c then 1 else 0

/-- The diagonal matrix that negates the coordinates `i` and `j`. -/
def doubleFlip (i j : ℕ) : Matrix (Fin l) (Fin l) ℝ :=
  Matrix.diagonal fun r => if (r : ℕ) = i ∨ (r : ℕ) = j then -1 else 1

/-- A lift commuting with the internal symmetries. -/
def IsCentralLift {l : ℕ} (x : P.G l) (A : Matrix (Fin l) (Fin l) ℝ) : Prop :=
  (P.matrix l x) = A ∧ ∀ z, P.ρ l z = 1 → x * z = z * x

/-- The splitting of the extended group at the hyperplane reflection in the coordinate `s`: the
element of sign `-1` over that reflection that is the image of `e₁ e₂ e₃ e₄`, with
`(e₁, e₂, e₃, e₄)` the coordinates `(s, a, a + 1, a + 2)`, under the canonical map of the spin
group, written as a product of two commutators of central lifts. It exists, is unique, is an
involution and commutes with the subgroup fixing `s` (`nonempty_splitting`, `Splitting.mul_self`,
`Splitting.commute`).


-/
structure Splitting (s a : ℕ) (hs : Disjoint {s} (auxiliary a)) where
  /-- The involution. -/
  element : P.extended {s} a
  sign_element : P.sign {s} a element = -1
  rho_element : ((P.extendedRho {s} a hs element).1 : Matrix ({s} : Finset ℕ) ({s} : Finset ℕ) ℝ) = -1
  spinLift : ∃ x y x' y', P.IsCentralLift x (quarterTurn s a) ∧
    P.IsCentralLift y (doubleFlip a (a + 1)) ∧
    P.IsCentralLift x' (quarterTurn (a + 1) (a + 2)) ∧
    P.IsCentralLift y' (doubleFlip (a + 2) s) ∧
    element.1.2 = x * y * x⁻¹ * y⁻¹ * (x' * y' * x'⁻¹ * y'⁻¹)

/-- A choice, for all coordinates and auxiliary triples, of the canonical splittings. -/
abbrev Splittings :=
  ∀ (s a : ℕ) (hs : Disjoint {s} (auxiliary a)), P.Splitting s a hs

end StableSymmetryType

end StableHomotopy

end Canon

end
