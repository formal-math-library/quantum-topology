/-
The scalar subfactor planar algebra.
-/
import Canon.PlanarAlgebra.Shaded.Subfactor
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Multilinear.Pi
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# The scalar planar algebra

Every space is `ℂ` and a tangle multiplies the arguments in its discs. It is the planar algebra of
the subfactor of index one, with loop parameter one.
-/

namespace ShadedPlanar

/-- The scalar operations: a tangle multiplies its arguments and the involution conjugates. -/
noncomputable def scalarOperations : Operations fun _ : Colour => ℂ where
  act T x := ((discs T.word).map x).prod
  star z := (starRingEnd ℂ) z

variable {ι : Type}

theorem perm_discs_of_step {X : ι → Colour} {w w' : List (Slice ι)} (h : Step X w w') :
    (discs w).Perm (discs w') := by
  obtain ⟨u, v, l, l', rfl, rfl, h⟩ := h
  simp only [discs_append]
  refine (List.Perm.append_left _ ?_).append_right _
  rcases h with ⟨⟨p, rfl | rfl⟩, rfl⟩ | ⟨g, k, d, rfl, rfl⟩ | ⟨p, i, rfl, rfl | rfl⟩
  · exact List.Perm.refl []
  · exact List.Perm.refl []
  · cases g <;> cases k <;>
      simp [discs_cons, discs_nil, Slice.setPos, Slice.name?, List.Perm.swap]
  · simp [discs_append, discs_cons, discs_nil, discs_mins, discs_maxes, Slice.name?]
  · simp [discs_append, discs_cons, discs_nil, discs_mins, discs_maxes, Slice.name?]

theorem scalarOperations_act_isotopic {X : ι → Colour} {Y : Colour} {T T' : Picture X Y}
    (h : Isotopic T T') (x : ι → ℂ) :
    scalarOperations.act T x = scalarOperations.act T' x := by
  induction h with
  | rel a b hab => exact ((perm_discs_of_step hab).map x).prod_eq
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem scalarOperations_multilinear {X : ι → Colour} {Y : Colour} (T : Picture X Y) :
    ∃ f : MultilinearMap ℂ (fun _ : ι => ℂ) ℂ, ∀ x, f x = scalarOperations.act T x := by
  classical
  have : Fintype ι := ⟨(discs T.word).toFinset, fun i => List.mem_toFinset.2 (T.mem i)⟩
  refine ⟨MultilinearMap.mkPiAlgebra ℂ ι ℂ, fun x => ?_⟩
  rw [MultilinearMap.mkPiAlgebra_apply]
  show _ = ((discs T.word).map x).prod
  rw [← List.prod_toFinset x T.nodup]
  exact Finset.prod_congr (Finset.ext fun i => by simp [T.mem i]) fun _ _ => rfl

theorem prod_map_flatMap {κ α : Type} (f : α → List κ) (x : κ → ℂ) (l : List α) :
    ((l.flatMap f).map x).prod = (l.map fun a => ((f a).map x).prod).prod := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]

theorem scalarOperations_isPlanarStarAlgebra : IsPlanarStarAlgebra scalarOperations where
  multilinear := scalarOperations_multilinear
  isotopic := scalarOperations_act_isotopic
  act_one x := mul_one (x ())
  act_relabel T e x := by
    show ((discs (T.word.map fun g => (g.map e.symm).shift 0)).map _).prod = _
    rw [discs_map_shift, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun i _ => by simp)
  act_glue T S x := by
    show ((discs (glueWord _ _)).map x).prod = _
    rw [discs_glueWord, prod_map_flatMap]
    exact congrArg List.prod (List.map_congr_left fun j _ => by
      rw [List.map_map]; rfl)
  star_star z := Complex.conj_conj z
  star_add := map_add _
  star_smul a z := map_mul _ a z
  act_mirror T x := by
    show ((discs (mirrorWord _ 0 T.word)).map _).prod = (starRingEnd ℂ) _
    rw [discs_mirrorWord]
    show ((discs T.word).map fun i => (starRingEnd ℂ) (x i)).prod =
      (starRingEnd ℂ) ((discs T.word).map x).prod
    rw [map_list_prod, List.map_map]
    rfl

theorem scalarOperations_hasLoopValue : HasLoopValue scalarOperations 1 :=
  fun {ι} {X} {Y} T T' u v p hT' hT x => by
    show ((discs T'.word).map x).prod = (1 : ℂ) • ((discs T.word).map x).prod
    rw [hT', hT, one_smul]
    simp [discs_append, discs_cons, Slice.name?]

theorem scalarOperations_scalar (s : Bool) (z : ℂ) : scalarOperations.scalar s z = z := by
  have h : ∃! c : ℂ, c • scalarOperations.empty s = z := ⟨z, mul_one z, fun c hc => by
    rw [← hc]; exact (mul_one c).symm⟩
  rw [Operations.scalar, dif_pos h]
  exact h.unique h.exists.choose_spec (mul_one z)

theorem scalarOperations_rightTrace (s : Bool) (n : ℕ) (z : ℂ) :
    scalarOperations.rightTrace (s := s) (n := n) z = z := by
  rw [Operations.rightTrace, scalarOperations_scalar]
  show ((discs (Slice.disc 0 () :: maxes 0 n)).map fun _ => z).prod = z
  simp [discs_cons, discs_maxes, Slice.name?]

theorem scalarOperations_leftTrace (s : Bool) (n : ℕ) (z : ℂ) :
    scalarOperations.leftTrace (s := s) (n := n) z = z := by
  rw [Operations.leftTrace, scalarOperations_scalar]
  show ((discs (mins 0 n ++ Slice.disc n () :: (maxes 0 n ++ maxes 0 n))).map fun _ => z).prod = z
  simp [discs_append, discs_cons, discs_mins, discs_maxes, Slice.name?]

theorem scalarOperations_mul (s : Bool) (n : ℕ) (z z' : ℂ) :
    scalarOperations.mul (s := s) (n := n) z z' = z * z' := by
  show ((discs (Slice.disc 0 false :: Slice.disc (2 * n) true :: maxes n n)).map
    fun b => bif b then z' else z).prod = z * z'
  simp [discs_cons, discs_maxes, Slice.name?]

theorem scalarOperations_isSubfactor : IsSubfactor scalarOperations 1 where
  toIsPlanarStarAlgebra := scalarOperations_isPlanarStarAlgebra
  finiteDimensional _ := FiniteDimensional.finiteDimensional_self ℂ
  empty_ne_zero _ h := absurd (show (1 : ℂ) = 0 from h) one_ne_zero
  exists_smul_empty _ z := ⟨z, mul_one z⟩
  pos_delta := one_pos
  loop := by rw [Complex.ofReal_one]; exact scalarOperations_hasLoopValue
  spherical s n z := by rw [scalarOperations_leftTrace, scalarOperations_rightTrace]
  positive n z hz := by
    refine ⟨Complex.normSq z, Complex.normSq_pos.2 hz, ?_⟩
    rw [scalarOperations_mul, scalarOperations_rightTrace, mul_comm]
    exact Complex.mul_conj z

end ShadedPlanar
