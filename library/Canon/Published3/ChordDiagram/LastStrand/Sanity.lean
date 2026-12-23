/-
Tests for the splitting of the Drinfeld–Kohno Lie algebra by its last strand.
-/
import Canon.Published3.ChordDiagram.LastStrand
import Canon.Published3.ChordDiagram.HorizontalEnveloping
import Canon.Lemmas.Algebra.Lie.FreeGraded
import Canon.Lemmas.ChordDiagram.DrinfeldKohno

/-!
# Tests for the splitting by the last strand

* The image of the free Lie algebra is an ideal, and the subalgebra of the other strands is a
  complement of it.
* Adding a strand on the right embeds `t_n` in `t_{n+1}` with the subalgebra of the other strands as
  its image.
* Over a field of characteristic zero the map from the free Lie algebra is injective.
* On two strands the subalgebra is zero, and on three strands it is the line of `t_01`.
-/

noncomputable section

namespace Published3.LastStrandSanity

open ChordDiagram ChordDiagram.DrinfeldKohnoLieAlgebra DrinfeldKohno

attribute [local instance 100] LieRing.ofAssociativeRing

variable (R : Type*) [CommRing R] (n : ℕ)

/-- Value. The letter `i` goes to the generator of the strand `i` and the last strand. -/
theorem lastStrand_of (i : Fin n) :
    lastStrand R n (FreeLieAlgebra.of R i) =
      gen R i.castSucc (Fin.last n) (Fin.castSucc_lt_last i).ne :=
  FreeLieAlgebra.lift_of_apply _ i

/-- An element whose brackets with the generators at the last strand lie in the image of the free
Lie algebra has all its brackets with this image there. -/
theorem lie_lastStrand_mem {a : DrinfeldKohnoLieAlgebra R (n + 1)}
    (h : ∀ i, ⁅a, lastStrand R n (FreeLieAlgebra.of R i)⁆ ∈ (lastStrand R n).range)
    (u : FreeLieAlgebra R (Fin n)) : ⁅a, lastStrand R n u⁆ ∈ (lastStrand R n).range := by
  let S : LieSubalgebra R (FreeLieAlgebra R (Fin n)) :=
    { carrier := {u | ⁅a, lastStrand R n u⁆ ∈ (lastStrand R n).range}
      add_mem' := fun {u v} hu hv => by
        change ⁅a, lastStrand R n (u + v)⁆ ∈ (lastStrand R n).range
        rw [map_add, lie_add]
        exact add_mem hu hv
      zero_mem' := by
        change ⁅a, lastStrand R n 0⁆ ∈ (lastStrand R n).range
        rw [map_zero, lie_zero]
        exact zero_mem _
      smul_mem' := fun c u hu => by
        change ⁅a, lastStrand R n (c • u)⁆ ∈ (lastStrand R n).range
        rw [map_smul, lie_smul]
        exact (lastStrand R n).range.smul_mem c hu
      lie_mem' := fun {u v} hu hv => by
        change ⁅a, lastStrand R n ⁅u, v⁆⁆ ∈ (lastStrand R n).range
        rw [LieHom.map_lie, leibniz_lie]
        exact add_mem ((lastStrand R n).range.lie_mem hu ⟨v, rfl⟩)
          ((lastStrand R n).range.lie_mem ⟨u, rfl⟩ hv) }
  have hS : S.incl.comp (FreeLieAlgebra.lift R fun i => (⟨FreeLieAlgebra.of R i, h i⟩ : S)) =
      LieHom.id := by
    ext i
    simp
  have hu : S.incl (FreeLieAlgebra.lift R (fun i => (⟨FreeLieAlgebra.of R i, h i⟩ : S)) u) = u :=
    LieHom.congr_fun hS u
  rw [← hu]
  exact (FreeLieAlgebra.lift R (fun i => (⟨FreeLieAlgebra.of R i, h i⟩ : S)) u).2

/-- The generators at the last strand lie in the image of the free Lie algebra. -/
theorem genFamily_last_mem (i : Fin n) :
    genFamily R i.castSucc (Fin.last n) ∈ (lastStrand R n).range :=
  ⟨FreeLieAlgebra.of R i, (lastStrand_of R n i).trans (genFamily_of_ne R _).symm⟩

/-- The bracket of `t_ij` and `t_{i,n+1}` is that of `t_{i,n+1}` and `t_{j,n+1}`. -/
theorem lie_genFamily_last {i j : Fin n} (h : i ≠ j) :
    ⁅genFamily R i.castSucc j.castSucc, genFamily R i.castSucc (Fin.last n)⁆ =
      ⁅genFamily R i.castSucc (Fin.last n), genFamily R j.castSucc (Fin.last n)⁆ := by
  have h1 := lie_genFamily_add R i.castSucc (Fin.last n) j.castSucc (Fin.castSucc_lt_last i).ne
    (Fin.castSucc_inj.not.2 h) (Fin.castSucc_lt_last j).ne'
  rw [lie_add, genFamily_comm R (Fin.last n), add_eq_zero_iff_eq_neg] at h1
  rw [← lie_skew, h1, neg_neg]

/-- Property. The image of the free Lie algebra is an ideal. -/
theorem lie_mem_range_lastStrand (a b : DrinfeldKohnoLieAlgebra R (n + 1))
    (hb : b ∈ (lastStrand R n).range) : ⁅a, b⁆ ∈ (lastStrand R n).range := by
  obtain ⟨u, rfl⟩ := hb
  have ha : a ∈ LieSubalgebra.lieSpan R (DrinfeldKohnoLieAlgebra R (n + 1))
      {x | ∃ i j, i ≠ j ∧ x = genFamily R i j} := by
    rw [lieSpan_genFamily]
    exact LieSubalgebra.mem_top a
  induction ha using LieSubalgebra.lieSpan_induction generalizing u with
  | mem a ha =>
    obtain ⟨i, j, hij, rfl⟩ := ha
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact absurd rfl hij
      | cast j =>
        rw [genFamily_comm]
        exact (lastStrand R n).range.lie_mem (genFamily_last_mem R n j) ⟨u, rfl⟩
    | cast i =>
      induction j using Fin.lastCases with
      | last => exact (lastStrand R n).range.lie_mem (genFamily_last_mem R n i) ⟨u, rfl⟩
      | cast j =>
        refine lie_lastStrand_mem R n (fun l => ?_) u
        rw [lastStrand_of, ← genFamily_of_ne]
        have hij' : i ≠ j := fun h => hij (congrArg _ h)
        rcases eq_or_ne l i with rfl | hi
        · rw [lie_genFamily_last R n hij']
          exact (lastStrand R n).range.lie_mem (genFamily_last_mem R n _) (genFamily_last_mem R n _)
        · rcases eq_or_ne l j with rfl | hj
          · rw [genFamily_comm, lie_genFamily_last R n hij'.symm]
            exact (lastStrand R n).range.lie_mem (genFamily_last_mem R n _)
              (genFamily_last_mem R n _)
          · rw [lie_genFamily_of_disjoint R _ _ _ _ hij (Fin.castSucc_lt_last l).ne
              (Fin.castSucc_inj.not.2 hi.symm) (Fin.castSucc_lt_last i).ne
              (Fin.castSucc_inj.not.2 hj.symm) (Fin.castSucc_lt_last j).ne]
            exact zero_mem _
  | zero => rw [zero_lie]; exact zero_mem _
  | add a b _ _ ha hb => rw [add_lie]; exact add_mem (ha u) (hb u)
  | smul c a _ ha => rw [smul_lie]; exact (lastStrand R n).range.smul_mem c (ha u)
  | lie a b _ _ ha hb =>
    rw [lie_lie]
    obtain ⟨v, hv⟩ := hb u
    obtain ⟨w, hw⟩ := ha u
    rw [← hv, ← hw]
    exact sub_mem (ha v) (hb w)

/-- Property. Adding a strand on the right embeds `t_n` in `t_{n+1}`; its image is the subalgebra of
the other strands, and removing the last strand, with its chords, inverts it. -/
theorem exists_embedding :
    ∃ (φ : DrinfeldKohnoLieAlgebra R n →ₗ⁅R⁆ DrinfeldKohnoLieAlgebra R (n + 1))
      (π : DrinfeldKohnoLieAlgebra R (n + 1) →ₗ⁅R⁆ DrinfeldKohnoLieAlgebra R n),
      (∀ i j, φ (genFamily R i j) = genFamily R i.castSucc j.castSucc) ∧
        (∀ u, π (lastStrand R n u) = 0) ∧ (∀ a, π (φ a) = a) ∧ φ.range = otherStrands R n := by
  obtain ⟨φ, hφ⟩ := exists_lieHom R
    (fun i j : Fin n => genFamily R i.castSucc j.castSucc)
    (fun i j _ => genFamily_comm R _ _)
    (fun i j l m hij hlm h1 h2 h3 h4 => lie_genFamily_of_disjoint R _ _ _ _
      (Fin.castSucc_inj.not.2 hij) (Fin.castSucc_inj.not.2 hlm) (Fin.castSucc_inj.not.2 h1)
      (Fin.castSucc_inj.not.2 h2) (Fin.castSucc_inj.not.2 h3) (Fin.castSucc_inj.not.2 h4))
    (fun i j l hij hil hjl => lie_genFamily_add R _ _ _ (Fin.castSucc_inj.not.2 hij)
      (Fin.castSucc_inj.not.2 hil) (Fin.castSucc_inj.not.2 hjl))
  let x : Fin (n + 1) → Fin (n + 1) → DrinfeldKohnoLieAlgebra R n := fun i j =>
    Fin.lastCases (motive := fun _ => DrinfeldKohnoLieAlgebra R n) 0 (fun i =>
      Fin.lastCases (motive := fun _ => DrinfeldKohnoLieAlgebra R n) 0 (genFamily R i) j) i
  have x1 : ∀ j, x (Fin.last n) j = 0 := fun j => by simp [x]
  have x2 : ∀ i, x i (Fin.last n) = 0 := fun i => by
    induction i using Fin.lastCases with
    | last => exact x1 _
    | cast i => simp [x]
  have x3 : ∀ i j : Fin n, x i.castSucc j.castSucc = genFamily R i j := fun i j => by simp [x]
  obtain ⟨π, hπ⟩ := exists_lieHom R x
    (fun i j _ => by
      induction i using Fin.lastCases with
      | last => rw [x1, x2]
      | cast i =>
        induction j using Fin.lastCases with
        | last => rw [x1, x2]
        | cast j => rw [x3, x3, genFamily_comm])
    (fun i j l m hij hlm h1 h2 h3 h4 => by
      induction i using Fin.lastCases with
      | last => rw [x1, zero_lie]
      | cast i =>
        induction j using Fin.lastCases with
        | last => rw [x2, zero_lie]
        | cast j =>
          induction l using Fin.lastCases with
          | last => rw [x1, lie_zero]
          | cast l =>
            induction m using Fin.lastCases with
            | last => rw [x2, lie_zero]
            | cast m =>
              rw [x3, x3]
              exact lie_genFamily_of_disjoint R _ _ _ _ (Fin.castSucc_inj.not.1 hij)
                (Fin.castSucc_inj.not.1 hlm) (Fin.castSucc_inj.not.1 h1)
                (Fin.castSucc_inj.not.1 h2) (Fin.castSucc_inj.not.1 h3)
                (Fin.castSucc_inj.not.1 h4))
    (fun i j l hij hil hjl => by
      induction i using Fin.lastCases with
      | last => rw [x1, zero_lie]
      | cast i =>
        induction j using Fin.lastCases with
        | last => rw [x2, zero_lie]
        | cast j =>
          induction l using Fin.lastCases with
          | last => rw [x2, x2, add_zero, lie_zero]
          | cast l =>
            rw [x3, x3, x3]
            exact lie_genFamily_add R _ _ _ (Fin.castSucc_inj.not.1 hij)
              (Fin.castSucc_inj.not.1 hil) (Fin.castSucc_inj.not.1 hjl))
  have h1 : ∀ i j, φ (genFamily R i j) = genFamily R i.castSucc j.castSucc := fun i j => by
    rcases eq_or_ne i j with rfl | h
    · rw [genFamily, genFamily, dif_pos rfl, dif_pos rfl, map_zero]
    · rw [genFamily_of_ne R h, hφ]
  refine ⟨φ, π, h1, fun u => ?_, fun a => ?_, le_antisymm ?_ ?_⟩
  · have h : π.comp (lastStrand R n) = 0 := by
      ext i
      change π (lastStrand R n (FreeLieAlgebra.of R i)) = 0
      rw [lastStrand_of, hπ, x2]
    exact LieHom.congr_fun h u
  · have h : π.comp φ = LieHom.id := lieHom_ext R fun i j hij => by
      change π (φ (gen R i j hij)) = gen R i j hij
      rw [hφ, genFamily_of_ne R (Fin.castSucc_inj.not.2 hij), hπ, x3, genFamily_of_ne R hij]
    exact LieHom.congr_fun h a
  · rintro _ ⟨a, rfl⟩
    have ha : a ∈ LieSubalgebra.lieSpan R (DrinfeldKohnoLieAlgebra R n)
        {x | ∃ i j, i ≠ j ∧ x = genFamily R i j} := by
      rw [lieSpan_genFamily]
      exact LieSubalgebra.mem_top a
    change φ a ∈ otherStrands R n
    induction ha using LieSubalgebra.lieSpan_induction with
    | mem a ha =>
      obtain ⟨i, j, hij, rfl⟩ := ha
      rw [h1]
      exact LieSubalgebra.subset_lieSpan ⟨i, j, hij, (genFamily_of_ne R _).symm⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul c a _ ha => rw [map_smul]; exact (otherStrands R n).smul_mem c ha
    | lie a b _ _ ha hb => rw [LieHom.map_lie]; exact (otherStrands R n).lie_mem ha hb
  · refine LieSubalgebra.lieSpan_le.2 ?_
    rintro _ ⟨i, j, h, rfl⟩
    exact ⟨gen R i j h, (hφ i j h).trans (genFamily_of_ne R _)⟩

/-- Property. The subalgebra of the other strands is a complement of the image of the free Lie
algebra. -/
theorem isCompl_otherStrands :
    IsCompl (otherStrands R n).toSubmodule (lastStrand R n).range.toSubmodule := by
  obtain ⟨φ, π, hφ, hπ, hπφ, hr⟩ := exists_embedding R n
  constructor
  · rw [Submodule.disjoint_def]
    rintro x hx ⟨u, rfl⟩
    have hx' : lastStrand R n u ∈ φ.range := hr ▸ hx
    obtain ⟨a, ha⟩ := hx'
    have h1 : a = 0 := by
      rw [← hπφ a, ← hπ u]
      exact congrArg π ha
    change lastStrand R n u = 0
    rw [← ha, h1]
    exact map_zero φ
  · rw [codisjoint_iff, eq_top_iff]
    rintro a -
    have ha : a ∈ LieSubalgebra.lieSpan R (DrinfeldKohnoLieAlgebra R (n + 1))
        {x | ∃ i j, i ≠ j ∧ x = genFamily R i j} := by
      rw [lieSpan_genFamily]
      exact LieSubalgebra.mem_top a
    induction ha using LieSubalgebra.lieSpan_induction with
    | mem a ha =>
      obtain ⟨i, j, hij, rfl⟩ := ha
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => exact absurd rfl hij
        | cast j =>
          rw [genFamily_comm]
          exact Submodule.mem_sup_right (genFamily_last_mem R n j)
      | cast i =>
        induction j using Fin.lastCases with
        | last => exact Submodule.mem_sup_right (genFamily_last_mem R n i)
        | cast j =>
          refine Submodule.mem_sup_left ?_
          change _ ∈ otherStrands R n
          rw [← hr, ← hφ]
          exact ⟨_, rfl⟩
    | zero => exact zero_mem _
    | add a b _ _ ha hb => exact add_mem ha hb
    | smul c a _ ha => exact Submodule.smul_mem _ c ha
    | lie a b _ _ ha hb =>
      obtain ⟨x, hx, u, hu, rfl⟩ := Submodule.mem_sup.1 ha
      obtain ⟨y, hy, v, hv, rfl⟩ := Submodule.mem_sup.1 hb
      have h1 : ⁅x, v⁆ ∈ (lastStrand R n).range := lie_mem_range_lastStrand R n x v hv
      have h2 : ⁅u, y + v⁆ ∈ (lastStrand R n).range := by
        rw [← lie_skew]
        exact neg_mem (lie_mem_range_lastStrand R n (y + v) u hu)
      rw [add_lie, lie_add, add_assoc]
      exact Submodule.add_mem_sup ((otherStrands R n).lie_mem hx hy) (add_mem h1 h2)

/-- Property. Over a field of characteristic zero the image of the free Lie algebra is free. -/
theorem lastStrand_injective (K : Type*) [Field K] [CharZero K] :
    Function.Injective (lastStrand K n) := by
  have h : ∀ u, toHorizontal K (n + 1) (lastStrand K n u) =
      HorizontalAlgebra.strandFree K (Fin.last n) (FreeLieAlgebra.toFreeAlgebra K (Fin n) u) := by
    refine LieHom.congr_fun (f := (toHorizontal K (n + 1)).comp (lastStrand K n))
      (g := (AlgHom.toLieHom (HorizontalAlgebra.strandFree K (Fin.last n))).comp
        (FreeLieAlgebra.toFreeAlgebra K (Fin n))) ?_
    ext i
    change toHorizontal K (n + 1) (lastStrand K n (FreeLieAlgebra.of K i)) =
      HorizontalAlgebra.strandFree K (Fin.last n)
        (FreeLieAlgebra.toFreeAlgebra K (Fin n) (FreeLieAlgebra.of K i))
    rw [lastStrand_of, FreeLieAlgebra.toFreeAlgebra_of]
    exact (toHorizontal_genChord K (n + 1) _).trans
      (HorizontalAlgebra.strandFree_ι K (Fin.last n) i).symm
  intro u v huv
  refine FreeLieAlgebra.toFreeAlgebra_injective
    (HorizontalAlgebra.strandFree_injective (k := K) (Fin.last n) ?_)
  rw [← h, ← h, huv]

/-- Value. On two strands the subalgebra of the other strands is zero, and on three strands it is
spanned by the generator of the first two strands. -/
theorem otherStrands_of_le_two :
    otherStrands R 1 = ⊥ ∧
      (otherStrands R 2).toSubmodule = Submodule.span R {gen R (0 : Fin 3) 1 (by decide)} := by
  constructor
  · refine (LieSubalgebra.lieSpan_le.2 ?_).antisymm bot_le
    rintro _ ⟨i, j, h, rfl⟩
    exact absurd (Subsingleton.elim i j) h
  · let S : LieSubalgebra R (DrinfeldKohnoLieAlgebra R 3) :=
      { Submodule.span R {gen R (0 : Fin 3) 1 (by decide)} with
        lie_mem' := fun {a b} ha hb => by
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
          obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.1 hb
          rw [smul_lie, lie_smul, lie_self, smul_zero, smul_zero]
          exact Submodule.zero_mem _ }
    have h1 : otherStrands R 2 ≤ S := by
      refine LieSubalgebra.lieSpan_le.2 ?_
      rintro _ ⟨i, j, h, rfl⟩
      refine Submodule.subset_span ?_
      fin_cases i <;> fin_cases j
      · exact absurd rfl h
      · rfl
      · exact congrArg (genChord R) (Subtype.ext Sym2.eq_swap)
      · exact absurd rfl h
    refine le_antisymm h1 (Submodule.span_le.2 ?_)
    rintro _ rfl
    exact LieSubalgebra.subset_lieSpan ⟨0, 1, by decide, rfl⟩

end Published3.LastStrandSanity

end
