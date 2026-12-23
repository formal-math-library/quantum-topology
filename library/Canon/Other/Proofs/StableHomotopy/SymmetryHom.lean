import Canon.Other.Proofs.StableHomotopy.SymmetryType
import Canon.Other.Proofs.StableHomotopy.ThomContraction
import Canon.Other.Proofs.Lemmas.StableHomotopy.CanonicalSplitting

/-!
# The homomorphisms between the groups of a stable symmetry type

The groups `H(S)` and `Ĥ(S)` are compact, natural in the finite set of coordinates, and a splitting
at the coordinate `s` extends the inclusion `H(S \ s) → Ĥ(S)` to the product with the group of
signs.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open Matrix

/-- The inclusion of a finite set of coordinates in a larger one. -/
def coordIncl {S T : Finset ℕ} (h : S ⊆ T) : S ↪ T :=
  Subtype.impEmbedding _ _ fun _ hx => h hx

@[simp]
theorem coe_coordIncl {S T : Finset ℕ} (h : S ⊆ T) (x : S) :
    ((coordIncl h x : T) : ℕ) = (x : ℕ) := rfl

theorem mem_range_coordIncl {S T : Finset ℕ} (h : S ⊆ T) {x : T} :
    x ∈ Set.range (coordIncl h) ↔ (x : ℕ) ∈ S :=
  ⟨fun ⟨y, hy⟩ => by rw [← hy]; exact y.2, fun hx => ⟨⟨x, hx⟩, Subtype.ext rfl⟩⟩

namespace StableSymmetryType

variable (P : StableSymmetryType) {l : ℕ}

theorem continuous_matrix (l : ℕ) : Continuous fun g : P.G l => P.matrix l g :=
  continuous_subtype_val.comp (P.continuous_ρ l)

theorem isClosed_subgroupOn (S : Finset ℕ) (l : ℕ) :
    IsClosed (P.subgroupOn S l : Set (P.G l)) := by
  change IsClosed {g | ∀ i j : Fin l, ((i : ℕ) ∉ (S : Set ℕ) ∨ (j : ℕ) ∉ (S : Set ℕ)) →
    P.matrix l g i j = if i = j then 1 else 0}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_eq ((P.continuous_matrix l).matrix_elem i j) continuous_const

instance (S : Finset ℕ) : CompactSpace (P.pullback S) :=
  isCompact_iff_compactSpace.1 (P.isClosed_subgroupOn S _).isCompact

theorem isClosed_extended (S : Finset ℕ) (a : ℕ) :
    IsClosed (P.extended S a : Set (ℤˣ × P.G (bound (S ∪ auxiliary a)))) := by
  change IsClosed {p : ℤˣ × P.G (bound (S ∪ auxiliary a)) |
    p.2 ∈ (P.pullback (S ∪ auxiliary a) : Set _) ∧
    ∀ k : Fin (bound (S ∪ auxiliary a)), (k : ℕ) ∈ auxiliary a → ∀ j,
      P.matrix _ p.2 k j = if k = j then (((p.1 : ℤˣ) : ℤ) : ℝ) else 0}
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine ((P.isClosed_subgroupOn _ _).preimage continuous_snd).inter
    (isClosed_iInter fun k => isClosed_iInter fun _ => isClosed_iInter fun j =>
      isClosed_eq (((P.continuous_matrix _).matrix_elem k j).comp continuous_snd) ?_)
  exact (continuous_of_discreteTopology (f := fun e : ℤˣ =>
    if k = j then ((e : ℤ) : ℝ) else 0)).comp continuous_fst

instance (S : Finset ℕ) (a : ℕ) : CompactSpace (P.extended S a) :=
  isCompact_iff_compactSpace.1 (P.isClosed_extended S a).isCompact

theorem continuous_pullbackRho (S : Finset ℕ) : Continuous (P.pullbackRho S) :=
  Continuous.subtype_mk (Continuous.matrix_submatrix
    ((P.continuous_matrix _).comp continuous_subtype_val) _ _) _

theorem continuous_extendedRho (S : Finset ℕ) (a : ℕ) (hS : Disjoint S (auxiliary a)) :
    Continuous (P.extendedRho S a hS) :=
  Continuous.subtype_mk (Continuous.matrix_submatrix
    ((P.continuous_matrix _).comp (continuous_snd.comp continuous_subtype_val)) _ _) _

theorem continuous_pullbackMap {S T : Finset ℕ} (h : S ⊆ T) : Continuous (P.pullbackMap h) :=
  ((P.continuous_incl _).comp continuous_subtype_val).subtype_mk _

theorem continuous_toExtended (S : Finset ℕ) (a : ℕ) (hS : Disjoint S (auxiliary a)) :
    Continuous (P.toExtended S a hS) :=
  (continuous_const.prodMk
    (continuous_subtype_val.comp (P.continuous_pullbackMap _))).subtype_mk _

theorem continuous_extendedMap {S T : Finset ℕ} (a : ℕ) (h : S ⊆ T) :
    Continuous (P.extendedMap a h) :=
  (((continuous_fst.comp continuous_subtype_val)).prodMk
    ((P.continuous_incl _).comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _

theorem pullbackMap_comp {S T U : Finset ℕ} (h : S ⊆ T) (h' : T ⊆ U) (g : P.pullback S) :
    P.pullbackMap h' (P.pullbackMap h g) = P.pullbackMap (h.trans h') g :=
  Subtype.ext (P.incl_trans _ _ _)

theorem extendedMap_comp {S T U : Finset ℕ} (a : ℕ) (h : S ⊆ T) (h' : T ⊆ U)
    (g : P.extended S a) :
    P.extendedMap a h' (P.extendedMap a h g) = P.extendedMap a (h.trans h') g :=
  Subtype.ext (Prod.ext rfl (P.incl_trans _ _ _))

theorem extendedMap_toExtended {S T : Finset ℕ} (a : ℕ) (h : S ⊆ T)
    (hS : Disjoint S (auxiliary a)) (hT : Disjoint T (auxiliary a)) (g : P.pullback S) :
    P.extendedMap a h (P.toExtended S a hS g) = P.toExtended T a hT (P.pullbackMap h g) := by
  refine Subtype.ext (Prod.ext rfl ?_)
  change P.incl _ (P.incl _ g.1) = P.incl _ (P.incl _ g.1)
  rw [P.incl_trans, P.incl_trans]

theorem sign_extendedMap {S T : Finset ℕ} (a : ℕ) (h : S ⊆ T) (g : P.extended S a) :
    P.sign T a (P.extendedMap a h g) = P.sign S a g := rfl

theorem sign_toExtended (S : Finset ℕ) (a : ℕ) (hS : Disjoint S (auxiliary a))
    (g : P.pullback S) : P.sign S a (P.toExtended S a hS g) = 1 := rfl

theorem matrix_incl_apply_of_lt {m : ℕ} (h : m ≤ l) (g : P.G m) {i j : Fin l} (hi : (i : ℕ) < m)
    (hj : (j : ℕ) < m) :
    P.matrix l (P.incl h g) i j = P.matrix m g ⟨i, hi⟩ ⟨j, hj⟩ := by
  simp [matrix_incl, extendMatrix, hi, hj]

theorem extendsMatrix_pullbackMap {S T : Finset ℕ} (h : S ⊆ T) (g : P.pullback S) :
    ExtendsMatrix (coordIncl h) (P.pullbackRho S g).1
      (P.pullbackRho T (P.pullbackMap h g)).1 := by
  refine ⟨fun i j => P.matrix_incl_apply_of_lt _ _ (lt_bound i.2) (lt_bound j.2), fun a b hab => ?_⟩
  refine (P.supportedOn_incl (Set.Subset.refl _) (bound_mono h) g.2 _ _
    (hab.imp (fun ha hs => ha ((mem_range_coordIncl h).2 hs))
      (fun hb hs => hb ((mem_range_coordIncl h).2 hs)))).trans ?_
  exact if_congr ⟨fun e => Subtype.ext (Fin.mk.inj e), fun e => e ▸ rfl⟩ rfl rfl

theorem extendsMatrix_extendedMap {S T : Finset ℕ} {a : ℕ} (h : S ⊆ T)
    (hS : Disjoint S (auxiliary a)) (hT : Disjoint T (auxiliary a)) (g : P.extended S a) :
    ExtendsMatrix (coordIncl h) (P.extendedRho S a hS g).1
      (P.extendedRho T a hT (P.extendedMap a h g)).1 := by
  refine ⟨fun i j => P.matrix_incl_apply_of_lt _ _
    (lt_bound (Finset.mem_union_left _ i.2)) (lt_bound (Finset.mem_union_left _ j.2)),
    fun x y hxy => ?_⟩
  refine (P.supportedOn_incl (Set.Subset.refl _) (bound_mono (Finset.union_subset_union_left h))
    g.2.1 _ _ ?_).trans
    (if_congr ⟨fun e => Subtype.ext (Fin.mk.inj e), fun e => e ▸ rfl⟩ rfl rfl)
  have key : ∀ z : T, z ∉ Set.range (coordIncl h) → (z : ℕ) ∉ (↑(S ∪ auxiliary a) : Set ℕ) :=
    fun z hz hm => by
      rcases Finset.mem_union.1 hm with hm | hm
      · exact hz ((mem_range_coordIncl h).2 hm)
      · exact Finset.disjoint_left.1 hT z.2 hm
  exact hxy.imp (key x) (key y)

theorem coe_extendedRho_toExtended (S : Finset ℕ) (a : ℕ) (hS : Disjoint S (auxiliary a))
    (g : P.pullback S) :
    (P.extendedRho S a hS (P.toExtended S a hS g)).1 = (P.pullbackRho S g).1 := by
  ext i j
  exact P.matrix_incl_apply_of_lt _ _ (lt_bound i.2) (lt_bound j.2)

theorem det_doubleFlip {i j : ℕ} (hij : i ≠ j) (hi : i < l) (hj : j < l) :
    (doubleFlip i j : Matrix (Fin l) (Fin l) ℝ).det = 1 := by
  rw [doubleFlip, Matrix.det_diagonal, Finset.prod_ite, Finset.prod_const_one, mul_one,
    Finset.prod_const,
    show Finset.univ.filter (fun r : Fin l => (r : ℕ) = i ∨ (r : ℕ) = j) =
      {⟨i, hi⟩, ⟨j, hj⟩} by ext r; simp [Fin.ext_iff],
    Finset.card_pair (by simp [hij])]
  norm_num

/-- The sign is surjective when `S` is not empty: the reflection in one coordinate of `S` and in
the three auxiliary ones has determinant one. -/
theorem sign_surjective {S : Finset ℕ} {s a : ℕ} (hS : Disjoint S (auxiliary a)) (hsS : s ∈ S) :
    Function.Surjective (P.sign S a) := by
  have hs : ∀ x ∈ auxiliary a, s ≠ x := fun x hx e => Finset.disjoint_left.1 hS hsS (e ▸ hx)
  have hb : ∀ x ∈ auxiliary a, x < bound (S ∪ auxiliary a) :=
    fun x hx => lt_bound (Finset.mem_union_right _ hx)
  have h0 : a ∈ auxiliary a := by simp [auxiliary]
  have h1 : a + 1 ∈ auxiliary a := by simp [auxiliary]
  have h2 : a + 2 ∈ auxiliary a := by simp [auxiliary]
  let l := bound (S ∪ auxiliary a)
  have hsl : s < l := lt_bound (Finset.mem_union_left _ hsS)
  let d : Fin l → ℝ := fun r => if (r : ℕ) = s ∨ (r : ℕ) ∈ auxiliary a then -1 else 1
  have he : Matrix.diagonal d = doubleFlip s a * doubleFlip (a + 1) (a + 2) := by
    rw [doubleFlip, doubleFlip, Matrix.diagonal_mul_diagonal]
    congr 1
    funext r
    have := hs a h0; have := hs _ h1; have := hs _ h2
    simp only [d, auxiliary, Finset.mem_insert, Finset.mem_singleton]
    split_ifs <;> first | omega | norm_num
  obtain ⟨g, hg⟩ := P.specialOrthogonal_le_range l ⟨Matrix.diagonal d,
      (Matrix.mem_orthogonalGroup_iff (Fin l) ℝ).2 (by
        rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        congr 1
        funext r
        simp only [d]
        split_ifs <;> norm_num)⟩ (by
      change (Matrix.diagonal d).det = 1
      rw [he, Matrix.det_mul, det_doubleFlip (hs a h0) hsl (hb a h0),
        det_doubleFlip (by omega) (hb _ h1) (hb _ h2), one_mul])
  have hm : P.matrix l g = Matrix.diagonal d := congrArg Subtype.val hg
  intro e
  rcases Int.units_eq_one_or e with rfl | rfl
  · exact ⟨1, map_one _⟩
  refine ⟨⟨(-1, g), fun i j hij => ?_, fun k hk j => ?_⟩, rfl⟩
  · rw [hm]
    rcases eq_or_ne i j with rfl | h
    · rw [Matrix.diagonal_apply_eq, if_pos rfl]
      have hn : (i : ℕ) ∉ S ∪ auxiliary a := by exact_mod_cast hij.elim id id
      simp only [Finset.mem_union, not_or] at hn
      exact if_neg fun h => h.elim (fun e => hn.1 (e ▸ hsS)) hn.2
    · rw [Matrix.diagonal_apply_ne _ h, if_neg h]
  · rw [hm, Matrix.diagonal_apply]
    split_ifs with h
    · simp [d, hk]
    · rfl

variable {P}

namespace Splitting

variable {s a : ℕ} {hs : Disjoint {s} (auxiliary a)} (σ : P.Splitting s a hs) {S : Finset ℕ}
  (hS : Disjoint S (auxiliary a)) (hsS : s ∈ S)

/-- The homomorphism of the signs to the extended group given by the splitting. -/
def signHom : ℤˣ →* P.extended S a where
  toFun e := if e = 1 then 1 else
    P.extendedMap a (Finset.singleton_subset_iff.2 hsS) σ.element
  map_one' := if_pos rfl
  map_mul' x y := by
    rcases Int.units_eq_one_or x with rfl | rfl <;> rcases Int.units_eq_one_or y with rfl | rfl <;>
      simp only [show (-1 : ℤˣ) ≠ 1 by decide, if_false, if_true, one_mul, mul_one,
        show (-1 : ℤˣ) * -1 = 1 by decide]
    rw [← map_mul, σ.mul_self, map_one]

theorem signHom_neg_one :
    σ.signHom hsS (-1) = P.extendedMap a (Finset.singleton_subset_iff.2 hsS) σ.element := by
  simp [signHom, show (-1 : ℤˣ) ≠ 1 by decide]

theorem commute_signHom (g : P.pullback (S.erase s)) (e : ℤˣ) :
    Commute (P.toExtended S a hS (P.pullbackMap (S.erase_subset s) g)) (σ.signHom hsS e) := by
  rcases Int.units_eq_one_or e with rfl | rfl
  · simp
  · rw [signHom_neg_one]
    exact (σ.commute S hS _ g).symm

/-- The middle arrow `H(S \ s) × {±1} → Ĥ(S)` of diagram (3.31): the inclusion times the sign
carried by the splitting, an involution centralising the image of `H(S \ s)`
(`Splitting.mul_self`, `Splitting.commute`).


-/
def prodHom : P.pullback (S.erase s) × ℤˣ →* P.extended S a where
  toFun x := P.toExtended S a hS (P.pullbackMap (S.erase_subset s) x.1) * σ.signHom hsS x.2
  map_one' := by simp
  map_mul' x y := by
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
    exact Commute.mul_mul_mul_comm (σ.commute_signHom hS hsS y.1 x.2) _ _

end Splitting

end StableSymmetryType

end StableHomotopy

end Canon

end
