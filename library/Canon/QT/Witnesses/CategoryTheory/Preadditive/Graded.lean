import Canon.CategoryTheory.Preadditive.Graded
import Canon.CategoryTheory.Preadditive.Graded.Sanity


open CategoryTheory Limits GradedPreadditive
open CategoryTheory.PreadditiveGradedSanity
open scoped Classical

namespace QT.Witnesses.CategoryTheory.Preadditive.Graded

noncomputable section

abbrev GrFree : Type 1 := Mat_ (ShiftZ 1)

def edeg {M N : GrFree} (i : M.ι) (j : N.ι) : ℤ := 1 * ((N.X j).n - (M.X i).n)

def mk {M N : GrFree} (m : M.ι → N.ι → ℤ) : M ⟶ N := fun i j => (m i j : ℤ)

theorem mk_comp {M N K : GrFree} (m : M.ι → N.ι → ℤ) (m' : N.ι → K.ι → ℤ) :
    mk m ≫ mk m' = mk (fun i k => ∑ j, m i j * m' j k) :=
  Mat_.hom_ext _ _ fun i k => by rw [Mat_.comp_apply]; rfl

theorem mk_add {M N : GrFree} (m m' : M.ι → N.ι → ℤ) : mk m + mk m' = mk (m + m') :=
  Mat_.hom_ext _ _ fun i j => by rw [Mat_.add_apply]; rfl

theorem id_eq_mk (M : GrFree) : 𝟙 M = mk (fun i j => if i = j then 1 else 0) :=
  Mat_.hom_ext _ _ fun i j => by
    by_cases h : i = j
    · subst h; rw [Mat_.id_apply_self]; simp only [mk, if_true]; rfl
    · rw [Mat_.id_apply_of_ne _ _ _ h]; simp only [mk, h, if_false]

def evalHom {M N : GrFree} (i : M.ι) (j : N.ι) : (M ⟶ N) →+ (M.X i ⟶ N.X j) where
  toFun f := f i j
  map_zero' := rfl
  map_add' f g := Mat_.add_apply f g i j

def homDegFree (M N : GrFree) (s : ℤ) : AddSubgroup (M ⟶ N) where
  carrier := {f | ∀ i j, s = edeg i j ∨ f i j = 0}
  zero_mem' := fun _ _ => Or.inr rfl
  add_mem' {f g} hf hg i j := by
    rcases hf i j with h | h
    · exact Or.inl h
    rcases hg i j with h' | h'
    · exact Or.inl h'
    · right; rw [Mat_.add_apply, h, h']; rfl
  neg_mem' {f} hf i j := by
    rcases hf i j with h | h
    · exact Or.inl h
    · right
      change evalHom i j (-f) = 0
      rw [map_neg]; change -(f i j) = 0; rw [h]; rfl

def projHom {M N : GrFree} (t : ℤ) : (M ⟶ N) →+ (M ⟶ N) where
  toFun f i j := if edeg i j = t then f i j else 0
  map_zero' := Mat_.hom_ext _ _ fun i j => by
    change (if edeg i j = t then (0 : ℤ) else 0) = 0; simp
  map_add' f g := Mat_.hom_ext _ _ fun i j => by
    rw [Mat_.add_apply]
    change (if edeg i j = t then (f i j + g i j : ℤ) else 0) =
      (if edeg i j = t then (f i j : ℤ) else 0) + (if edeg i j = t then (g i j : ℤ) else 0)
    split_ifs <;> simp

theorem projHom_mem {M N : GrFree} (t : ℤ) (f : M ⟶ N) : projHom t f ∈ homDegFree M N t :=
  fun i j => by
    by_cases h : edeg i j = t
    · exact Or.inl h.symm
    · right; change (if edeg i j = t then (f i j : ℤ) else 0) = 0; simp [h]

theorem projHom_of_mem {M N : GrFree} {s t : ℤ} {f : M ⟶ N} (hf : f ∈ homDegFree M N s) :
    projHom t f = if s = t then f else 0 := by
  refine Mat_.hom_ext _ _ fun i j => ?_
  change (if edeg i j = t then (f i j : ℤ) else 0) = _
  rcases hf i j with h | h
  · subst h
    by_cases hst : edeg i j = t
    · simp only [hst, if_true]
    · simp only [hst, if_false]; rfl
  · split_ifs <;> simp only [h] <;> rfl

theorem component_eq {M N : GrFree} (x : DirectSum ℤ fun s => homDegFree M N s) (t : ℤ) :
    ((x t : homDegFree M N t) : M ⟶ N) = projHom t (DirectSum.coeAddMonoidHom _ x) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of s y =>
    rw [DirectSum.coeAddMonoidHom_of, projHom_of_mem y.2]
    by_cases h : s = t
    · subst h; rw [DirectSum.of_eq_same, if_pos rfl]
    · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm h), if_neg h]; rfl
  | add x y hx hy => rw [DirectSum.add_apply, AddSubgroup.coe_add, hx, hy, map_add, map_add]

theorem isInternal_homDegFree (M N : GrFree) : DirectSum.IsInternal (homDegFree M N) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => DFinsupp.ext fun t => Subtype.ext ?_,
    fun f => ?_⟩
  · rw [component_eq, hx, map_zero]; rfl
  · let S : Finset ℤ := Finset.univ.image fun p : M.ι × N.ι => edeg p.1 p.2
    refine ⟨∑ t ∈ S, DirectSum.of (fun s => homDegFree M N s) t ⟨_, projHom_mem t f⟩, ?_⟩
    rw [map_sum]
    simp only [DirectSum.coeAddMonoidHom_of]
    refine Mat_.hom_ext _ _ fun i j => ?_
    refine (map_sum (evalHom i j) (fun t => projHom t f) S).trans ?_
    change ∑ t ∈ S, (if edeg i j = t then (f i j : ℤ) else 0) = f i j
    rw [Finset.sum_ite_eq]
    rw [if_pos (Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩)]

instance gradedFree_gradedPreadditive : GradedPreadditive GrFree where
  homDeg := homDegFree
  isInternal := isInternal_homDegFree
  id_mem M i j := by
    rw [id_eq_mk]
    by_cases h : i = j
    · subst h; left; simp [edeg]
    · right; change (if i = j then (1 : ℤ) else 0) = 0; simp [h]
  comp_mem {M N K s t f g} hf hg i k := by
    rw [Mat_.comp_apply]
    by_cases hst : s + t = edeg i k
    · exact Or.inl hst
    right
    refine Finset.sum_eq_zero fun j _ => ?_
    rcases hf i j with h | h
    · rcases hg j k with h' | h'
      · exact absurd (by rw [h, h']; simp only [edeg]; ring) hst
      · rw [h', comp_zero]
    · rw [h, zero_comp]

theorem mk_mem_homDeg {M N : GrFree} (m : M.ι → N.ι → ℤ) (s : ℤ) :
    mk m ∈ homDeg M N s ↔ ∀ i j, s = edeg i j ∨ m i j = 0 := Iff.rfl

abbrev sumObj (M N : GrFree) : GrFree := { ι := M.ι ⊕ N.ι, X := Sum.elim M.X N.X }

def fstMap (M N : GrFree) : sumObj M N ⟶ M :=
  mk fun k i => Sum.elim (fun i' => if i' = i then 1 else 0) (fun _ => 0) k

def sndMap (M N : GrFree) : sumObj M N ⟶ N :=
  mk fun k j => Sum.elim (fun _ => 0) (fun j' => if j' = j then 1 else 0) k

def inlMap (M N : GrFree) : M ⟶ sumObj M N :=
  mk fun i k => Sum.elim (fun i' => if i = i' then 1 else 0) (fun _ => 0) k

def inrMap (M N : GrFree) : N ⟶ sumObj M N :=
  mk fun j k => Sum.elim (fun _ => 0) (fun j' => if j = j' then 1 else 0) k

def bicone (M N : GrFree) : BinaryBicone M N where
  pt := sumObj M N
  fst := fstMap M N
  snd := sndMap M N
  inl := inlMap M N
  inr := inrMap M N
  inl_fst := by
    rw [inlMap, fstMap, mk_comp, id_eq_mk]; congr; funext i i'; simp [Fintype.sum_sum_type]
  inl_snd := by
    rw [inlMap, sndMap, mk_comp]; refine Mat_.hom_ext _ _ fun _ _ => ?_
    change ((∑ _, _ : ℤ)) = 0; simp [Fintype.sum_sum_type]
  inr_fst := by
    rw [inrMap, fstMap, mk_comp]; refine Mat_.hom_ext _ _ fun _ _ => ?_
    change ((∑ _, _ : ℤ)) = 0; simp [Fintype.sum_sum_type]
  inr_snd := by
    rw [inrMap, sndMap, mk_comp, id_eq_mk]; congr; funext j j'; simp [Fintype.sum_sum_type]

def bicone_isBilimit (M N : GrFree) : (bicone M N).IsBilimit :=
  isBinaryBilimitOfTotal _ (by
    change fstMap M N ≫ inlMap M N + sndMap M N ≫ inrMap M N = 𝟙 (sumObj M N)
    rw [fstMap, inlMap, sndMap, inrMap, mk_comp, mk_comp, mk_add, id_eq_mk]
    congr; funext k k'
    cases k <;> cases k' <;> simp [eq_comm])

theorem fstMap_mem (M N : GrFree) : fstMap M N ∈ homDeg (sumObj M N) M 0 :=
  (mk_mem_homDeg _ _).2 fun a b => by
    cases a with
    | inl i => by_cases h : i = b <;> simp [h, edeg]
    | inr j => simp

theorem sndMap_mem (M N : GrFree) : sndMap M N ∈ homDeg (sumObj M N) N 0 :=
  (mk_mem_homDeg _ _).2 fun a b => by
    cases a with
    | inl i => simp
    | inr j => by_cases h : j = b <;> simp [h, edeg]

theorem inlMap_mem (M N : GrFree) : inlMap M N ∈ homDeg M (sumObj M N) 0 :=
  (mk_mem_homDeg _ _).2 fun a b => by
    cases b with
    | inl i => by_cases h : a = i <;> simp [h, edeg]
    | inr j => simp

theorem inrMap_mem (M N : GrFree) : inrMap M N ∈ homDeg N (sumObj M N) 0 :=
  (mk_mem_homDeg _ _).2 fun a b => by
    cases b with
    | inl i => simp
    | inr j => by_cases h : a = j <;> simp [h, edeg]

instance gradedFree_gradedAdditive : GradedAdditive GrFree where
  hasZeroObject := ⟨⟨_, mat_isZero_empty _⟩⟩
  exists_bicone M N := ⟨bicone M N, ⟨bicone_isBilimit M N⟩, ⟨0, fstMap_mem M N⟩,
    ⟨0, sndMap_mem M N⟩, ⟨0, inlMap_mem M N⟩, ⟨0, inrMap_mem M N⟩⟩

theorem gradedFree_hasTranslation : HasTranslation GrFree := by
  intro M m
  let Mm : GrFree := { ι := M.ι, X := fun i => ⟨(M.X i).n + m⟩ }
  refine ⟨Mm, ⟨mk (M := M) (N := Mm) fun i j => if i = j then 1 else 0,
    mk (M := Mm) (N := M) fun i j => if i = j then 1 else 0, ?_, ?_⟩, ?_⟩
  · rw [mk_comp, id_eq_mk]; congr; funext i k; simp
  · rw [mk_comp, id_eq_mk]; congr; funext i k; simp
  · refine (mk_mem_homDeg _ _).2 fun i j => ?_
    by_cases h : i = j
    · subst h; left; simp [edeg, Mm]
    · right; change (if i = j then (1 : ℤ) else 0) = 0; simp [h]

def addCommGrpAddCat : AddCat.{0, 1} := ⟨AddCommGrpCat.{0}⟩

def moduleObjectRatPlane : ModuleObject ℚ AddCommGrpCat.{0} := ofModule ℚ (Fin 2 → ℚ)

end

end QT.Witnesses.CategoryTheory.Preadditive.Graded
