import Canon.Algebra.GradedBimod.GradedHom
import Canon.Lemmas.RingTheory.ExpressionConcat
import Canon.Lemmas.RingTheory.RealizationReflection
import Canon.RingTheory.RouquierComplex
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# The category of Bott–Samelson bimodules with its graded morphism spaces

For a realization of a Coxeter system over a commutative ring `k` with polynomial ring `R`, the
category `BSBim` has as objects the words `w` in the simple reflections, each standing for the
graded bimodule `B_w`, and as morphisms from `w` to `v` the bimodule maps `B_w → B_v` that are
finite sums of homogeneous ones, of arbitrary degrees. It is monoidal under `⊗_R`: concatenation
of words, `B_(w ++ v) = B_w ⊗_R B_v`, with the empty word, `B_∅ = R`, as unit.

* `BottSamelsonBimodule.BSBim P cs`: the category with its structure, bundled;
  `BottSamelsonBimodule.BSBim.obj P cs w`: the object of a word.
* `BottSamelsonBimodule.WordCat.homDegree`: the maps of a given degree;
  `BottSamelsonBimodule.WordCat.isInternal_piece`: `B_w` is graded by its pieces.
* `BottSamelsonBimodule.WordCat.tensorMap`: the tensor product of two maps.
-/

open CategoryTheory MonoidalCategory MulOpposite

universe u

namespace BottSamelsonBimodule

variable {R : Type*} [CommRing R] {ι : Type*} (s : ι → R →+* R)

/-- The right action of `R` on `BS(x)`, through the last slot. -/
noncomputable instance Expression.instModuleMulOpposite {m : ℕ} (x : Fin m → ι) :
    Module Rᵐᵒᵖ (Expression s x) :=
  Module.compHom (Expression s x)
    ((Expression.slot s x (Fin.last m)).comp (RingEquiv.toOpposite R).symm.toRingHom)

instance Expression.instSMulCommClass {m : ℕ} (x : Fin m → ι) :
    SMulCommClass R Rᵐᵒᵖ (Expression s x) :=
  ⟨fun a _ u => (mul_smul_comm a _ u).symm⟩

theorem Expression.smul_eq {m : ℕ} (x : Fin m → ι) (r : R) (u : Expression s x) :
    r • u = Expression.slot s x 0 r * u :=
  rfl

theorem Expression.op_smul_eq {m : ℕ} (x : Fin m → ι) (r : R) (u : Expression s x) :
    op r • u = Expression.slot s x (Fin.last m) r * u :=
  rfl

variable {σ : Type*} [SetLike σ R] [AddSubgroupClass σ R] (𝒜 : ℤ → σ) [GradedRing 𝒜]

/-- The objects of the category of Bott–Samelson bimodules: the words in the letters. -/
@[nolint unusedArguments]
def WordCat (_s : ι → R →+* R) (_𝒜 : ℤ → σ) : Type _ :=
  List ι

namespace WordCat

variable {s 𝒜}

/-- The object of a word. -/
abbrev mk (w : List ι) : WordCat s 𝒜 := w

/-- The word of an object. -/
abbrev word (X : WordCat s 𝒜) : List ι := X

omit [SetLike σ R] [AddSubgroupClass σ R] [GradedRing 𝒜] in
theorem ext {X Y : WordCat s 𝒜} (h : X.word = Y.word) : X = Y :=
  h

/-- The bimodule `B_w` of a word, without its grading. -/
abbrev Carrier (X : WordCat s 𝒜) : Type _ :=
  Expression s X.word.get

/-- The piece of degree `d` of `B_w`: total degree `d + n` for a word of `n` letters. -/
noncomputable abbrev piece (X : WordCat s 𝒜) (d : ℤ) : AddSubgroup X.Carrier :=
  Expression.piece s X.word.get 𝒜 d

/-- The bimodule maps of degree `n` from `B_w` to `B_v`. -/
noncomputable def homDegree (X Y : WordCat s 𝒜) (n : ℤ) : AddSubgroup (X.Carrier →+ Y.Carrier) :=
  GradedBimod.Hom R X.piece (GradedBimod.shift Y.piece n)

/-- The morphisms from `B_w` to `B_v`: the sums of bimodule maps of arbitrary degrees. -/
noncomputable def homSubgroup (X Y : WordCat s 𝒜) : AddSubgroup (X.Carrier →+ Y.Carrier) :=
  ⨆ n, homDegree X Y n

omit [AddSubgroupClass σ R] [GradedRing 𝒜] in
theorem mem_homDegree {X Y : WordCat s 𝒜} {n : ℤ} {f : X.Carrier →+ Y.Carrier} :
    f ∈ homDegree X Y n ↔ (∀ (r : R) u, f (r • u) = r • f u) ∧
      (∀ (r : R) u, f (op r • u) = op r • f u) ∧
        ∀ d, ∀ u ∈ X.piece d, f u ∈ Y.piece (d + n) :=
  Iff.rfl

omit [AddSubgroupClass σ R] [GradedRing 𝒜] in
/-- A homogeneous map is a morphism. -/
theorem mem_homSubgroup {X Y : WordCat s 𝒜} {n : ℤ} {f : X.Carrier →+ Y.Carrier}
    (hf : f ∈ homDegree X Y n) : f ∈ homSubgroup X Y :=
  AddSubgroup.mem_iSup_of_mem n hf

omit [AddSubgroupClass σ R] [GradedRing 𝒜] in
/-- An induction over the maps of each degree. -/
theorem homSubgroup_induction {X Y : WordCat s 𝒜} {p : (X.Carrier →+ Y.Carrier) → Prop}
    (hmem : ∀ n, ∀ f ∈ homDegree X Y n, p f) (h0 : p 0)
    (hadd : ∀ f g, p f → p g → p (f + g)) {f : X.Carrier →+ Y.Carrier}
    (hf : f ∈ homSubgroup X Y) : p f :=
  AddSubgroup.iSup_induction (fun n => homDegree X Y n) (C := p) hf hmem h0 hadd

omit [AddSubgroupClass σ R] [GradedRing 𝒜] in
theorem map_smul {X Y : WordCat s 𝒜} {f : X.Carrier →+ Y.Carrier} (hf : f ∈ homSubgroup X Y)
    (r : R) (u : X.Carrier) : f (r • u) = r • f u :=
  homSubgroup_induction (p := fun f => f (r • u) = r • f u) (fun _ _ h => h.1 r u)
    (by simp only [AddMonoidHom.zero_apply, smul_zero])
    (fun f g h h' => by simp only [AddMonoidHom.add_apply, h, h', smul_add]) hf

omit [AddSubgroupClass σ R] [GradedRing 𝒜] in
theorem map_op_smul {X Y : WordCat s 𝒜} {f : X.Carrier →+ Y.Carrier} (hf : f ∈ homSubgroup X Y)
    (r : R) (u : X.Carrier) : f (op r • u) = op r • f u :=
  homSubgroup_induction (p := fun f => f (op r • u) = op r • f u) (fun _ _ h => h.2.1 r u)
    (by simp only [AddMonoidHom.zero_apply, smul_zero])
    (fun f g h h' => by simp only [AddMonoidHom.add_apply, h, h', smul_add]) hf

omit [AddSubgroupClass σ R] [GradedRing 𝒜] in
theorem id_mem_homDegree (X : WordCat s 𝒜) : AddMonoidHom.id X.Carrier ∈ homDegree X X 0 :=
  mem_homDegree.mpr ⟨fun _ _ => rfl, fun _ _ => rfl, fun d u hu => by rwa [add_zero]⟩

omit [AddSubgroupClass σ R] [GradedRing 𝒜] in
/-- A composite has the sum of the degrees as degree. -/
theorem comp_mem_homDegree {X Y Z : WordCat s 𝒜} {i j : ℤ} {f : X.Carrier →+ Y.Carrier}
    {g : Y.Carrier →+ Z.Carrier} (hf : f ∈ homDegree X Y i) (hg : g ∈ homDegree Y Z j) :
    g.comp f ∈ homDegree X Z (i + j) := by
  refine mem_homDegree.mpr ⟨fun r u => ?_, fun r u => ?_, fun d u hu => ?_⟩
  · exact (congrArg g (hf.1 r u)).trans (hg.1 r (f u))
  · exact (congrArg g (hf.2.1 r u)).trans (hg.2.1 r (f u))
  · rw [← add_assoc]
    exact (mem_homDegree.mp hg).2.2 _ _ ((mem_homDegree.mp hf).2.2 d u hu)

omit [AddSubgroupClass σ R] [GradedRing 𝒜] in
theorem comp_mem_homSubgroup {X Y Z : WordCat s 𝒜} {f : X.Carrier →+ Y.Carrier}
    {g : Y.Carrier →+ Z.Carrier} (hf : f ∈ homSubgroup X Y) (hg : g ∈ homSubgroup Y Z) :
    g.comp f ∈ homSubgroup X Z :=
  homSubgroup_induction (p := fun f => g.comp f ∈ homSubgroup X Z)
    (fun i f hf => homSubgroup_induction (p := fun g => g.comp f ∈ homSubgroup X Z)
      (fun j _ hg => mem_homSubgroup (comp_mem_homDegree hf hg))
      (by simp only [AddMonoidHom.zero_comp, zero_mem])
      (fun g g' h h' => by rw [AddMonoidHom.add_comp]; exact add_mem h h') hg)
    (by simp only [AddMonoidHom.comp_zero, zero_mem])
    (fun f f' h h' => by rw [AddMonoidHom.comp_add]; exact add_mem h h') hf

noncomputable instance : Category (WordCat s 𝒜) where
  Hom X Y := homSubgroup X Y
  id X := ⟨AddMonoidHom.id X.Carrier, mem_homSubgroup (id_mem_homDegree X)⟩
  comp f g := ⟨g.1.comp f.1, comp_mem_homSubgroup f.2 g.2⟩

noncomputable instance : Preadditive (WordCat s 𝒜) where
  homGroup X Y := inferInstanceAs (AddCommGroup (homSubgroup X Y))
  add_comp _ _ _ f f' g := Subtype.ext (AddMonoidHom.ext fun u => map_add g.1 (f.1 u) (f'.1 u))
  comp_add _ _ _ _ _ _ := Subtype.ext (AddMonoidHom.ext fun _ => rfl)

/-- The map of bimodules underlying a morphism. -/
def toMap {X Y : WordCat s 𝒜} (f : X ⟶ Y) : X.Carrier →+ Y.Carrier :=
  f.1

/-- The morphism of a sum of homogeneous bimodule maps. -/
def ofMap {X Y : WordCat s 𝒜} (f : X.Carrier →+ Y.Carrier) (hf : f ∈ homSubgroup X Y) : X ⟶ Y :=
  ⟨f, hf⟩

omit [AddSubgroupClass σ R] [GradedRing 𝒜] in
theorem toMap_mem {X Y : WordCat s 𝒜} (f : X ⟶ Y) : toMap f ∈ homSubgroup X Y :=
  f.2

omit [AddSubgroupClass σ R] [GradedRing 𝒜] in
@[simp]
theorem toMap_id (X : WordCat s 𝒜) : toMap (𝟙 X) = AddMonoidHom.id X.Carrier :=
  rfl

omit [AddSubgroupClass σ R] [GradedRing 𝒜] in
@[simp]
theorem toMap_comp {X Y Z : WordCat s 𝒜} (f : X ⟶ Y) (g : Y ⟶ Z) :
    toMap (f ≫ g) = (toMap g).comp (toMap f) :=
  rfl

omit [AddSubgroupClass σ R] [GradedRing 𝒜] in
theorem hom_ext {X Y : WordCat s 𝒜} {f g : X ⟶ Y} (h : toMap f = toMap g) : f = g :=
  Subtype.ext h

/-- `B_w` is the direct sum of its pieces, for letters that preserve the degrees. -/
theorem isInternal_piece (hs : ∀ i e, ∀ r ∈ 𝒜 e, s i r ∈ 𝒜 e) (X : WordCat s 𝒜) :
    DirectSum.IsInternal X.piece :=
  Expression.isInternal_piece s X.word.get 𝒜 hs

/-- The concatenation of two words. -/
abbrev append (X Y : WordCat s 𝒜) : WordCat s 𝒜 :=
  (X.word ++ Y.word : List ι)

/-- `a ⊗ b` in `B_(w ++ v) = B_w ⊗_R B_v`. -/
noncomputable def tmul (X Y : WordCat s 𝒜) (a : X.Carrier) (b : Y.Carrier) :
    (X.append Y).Carrier :=
  Expression.inclLeft s X.word Y.word a * Expression.inclRight s X.word Y.word b

omit [SetLike σ R] [AddSubgroupClass σ R] [GradedRing 𝒜] in
/-- An additive map out of `B_(w ++ v)` is determined by its values on the `a ⊗ b`. -/
theorem ext_tmul {X Y : WordCat s 𝒜} {M : Type*} [AddCommGroup M]
    {F G : (X.append Y).Carrier →+ M} (h : ∀ a b, F (tmul X Y a b) = G (tmul X Y a b)) : F = G :=
  AddMonoidHom.ext fun u => Expression.concat_induction s X.word Y.word (p := fun u => F u = G u)
    (by simp only [map_zero]) (fun _ _ h h' => by simp only [map_add, h, h']) h u

/-- A product of homogeneous elements of the slots of `B_(w ++ v)` is `a ⊗ b` for homogeneous
`a` and `b`. -/
theorem prod_slot_eq_tmul (X Y : WordCat s 𝒜) (r : Fin ((X.word ++ Y.word).length + 1) → R)
    (ρ : Fin ((X.word ++ Y.word).length + 1) → ℤ) (hr : ∀ k, r k ∈ 𝒜 (ρ k))
    (t : Finset (Fin ((X.word ++ Y.word).length + 1))) :
    ∃ i j a b, a ∈ X.piece i ∧ b ∈ Y.piece j ∧
      (i + X.word.length) + (j + Y.word.length) = ∑ k ∈ t, ρ k ∧
      ∏ k ∈ t, Expression.slot s (X.word ++ Y.word).get k (r k) = tmul X Y a b := by
  induction t using Finset.cons_induction with
  | empty =>
    exact ⟨_, _, 1, 1, Expression.one_mem_piece s _ 𝒜, Expression.one_mem_piece s _ 𝒜, by simp,
      by simp [tmul]⟩
  | cons k t hk ih =>
    obtain ⟨i, j, a, b, ha, hb, hij, e⟩ := ih
    rw [Finset.prod_cons, e, Finset.sum_cons]
    have hk' := k.isLt
    simp only [List.length_append] at hk'
    by_cases h : k.val ≤ X.word.length
    · refine ⟨i + ρ k, j, _, b, Expression.mul_mem_piece s _ 𝒜 (by ring)
        (Expression.slot_mem_piece s X.word.get 𝒜 ⟨k.val, by omega⟩ (hr k)) ha, hb,
        by rw [← hij]; ring, ?_⟩
      rw [tmul, tmul, map_mul, ← mul_assoc]
      congr 2
      rw [Expression.inclLeft, Expression.shiftHom_slot]
      exact congrArg (fun k' => Expression.slot s (X.word ++ Y.word).get k' (r k))
        (Fin.ext (by simp))
    · refine ⟨i, j + ρ k, a, _, ha, Expression.mul_mem_piece s _ 𝒜 (by ring)
        (Expression.slot_mem_piece s Y.word.get 𝒜 ⟨k.val - X.word.length, by omega⟩ (hr k)) hb,
        by rw [← hij]; ring, ?_⟩
      rw [tmul, tmul, map_mul, mul_left_comm]
      congr 2
      rw [Expression.inclRight, Expression.shiftHom_slot]
      exact congrArg (fun k' => Expression.slot s (X.word ++ Y.word).get k' (r k))
        (Fin.ext (by simp; omega))

theorem tmul_mem_piece {X Y : WordCat s 𝒜} {i j : ℤ} {a : X.Carrier} {b : Y.Carrier}
    (ha : a ∈ X.piece i) (hb : b ∈ Y.piece j) : tmul X Y a b ∈ (X.append Y).piece (i + j) := by
  refine Expression.mul_mem_piece s _ 𝒜 (i := i - Y.word.length) (j := j - X.word.length) ?_
    (Expression.shiftHom_mem_piece s 𝒜 _ ?_ ha) (Expression.shiftHom_mem_piece s 𝒜 _ ?_ hb)
  all_goals (simp only [List.length_append, Nat.cast_add]; ring)

omit [SetLike σ R] [AddSubgroupClass σ R] [GradedRing 𝒜] in
/-- The left action on `a ⊗ b` is the one on `a`. -/
theorem smul_tmul (Z W : WordCat s 𝒜) (r : R) (a : Z.Carrier) (b : W.Carrier) :
    r • tmul Z W a b = tmul Z W (r • a) b := by
  rw [Expression.smul_eq, Expression.smul_eq, tmul, tmul, map_mul, mul_assoc,
    Expression.inclLeft, Expression.shiftHom_slot]
  exact congrArg (fun k => Expression.slot s (Z.word ++ W.word).get k r * _) (Fin.ext (by simp))

omit [SetLike σ R] [AddSubgroupClass σ R] [GradedRing 𝒜] in
/-- The right action on `a ⊗ b` is the one on `b`. -/
theorem op_smul_tmul (Z W : WordCat s 𝒜) (r : R) (a : Z.Carrier) (b : W.Carrier) :
    op r • tmul Z W a b = tmul Z W a (op r • b) := by
  rw [Expression.op_smul_eq, Expression.op_smul_eq, tmul, tmul, map_mul, mul_left_comm]
  congr 2
  rw [Expression.inclRight, Expression.shiftHom_slot]
  exact congrArg (fun k => Expression.slot s (Z.word ++ W.word).get k r) (Fin.ext (by simp))

omit [SetLike σ R] [AddSubgroupClass σ R] [GradedRing 𝒜] in
/-- Elements of `R` pass across the sign `⊗`. -/
theorem tmul_balanced (Z W : WordCat s 𝒜) (r : R) (a : Z.Carrier) (b : W.Carrier) :
    tmul Z W (op r • a) b = tmul Z W a (r • b) := by
  rw [tmul, tmul, Expression.op_smul_eq, Expression.smul_eq, map_mul, map_mul,
    Expression.inclLeft_slot_last]
  ring

omit [SetLike σ R] [AddSubgroupClass σ R] [GradedRing 𝒜] in
/-- An element fixed by every letter acts in the same way from both sides. -/
theorem smul_eq_op_smul (Z : WordCat s 𝒜) (u : Z.Carrier) {r : R} (h : ∀ i, s i r = r) :
    r • u = op r • u := by
  rw [Expression.smul_eq, Expression.op_smul_eq]
  suffices e : ∀ k, Expression.slot s Z.word.get k r = Expression.slot s Z.word.get 0 r by
    rw [e (Fin.last _)]
  intro k
  induction k using Fin.induction with
  | zero => rfl
  | succ j ih => exact (SlotTensor.slotHom_castSucc_eq_succ j (h _)).symm.trans ih

omit [AddSubgroupClass σ R] [GradedRing 𝒜] in
/-- Exactly one additive map sends each `a ⊗ b` to `F a ⊗ G b`. -/
theorem existsUnique_pair {X X' Y Y' : WordCat s 𝒜} (F : X.Carrier →+ X'.Carrier)
    (hF : F ∈ homSubgroup X X') (G : Y.Carrier →+ Y'.Carrier) (hG : G ∈ homSubgroup Y Y') :
    ∃! P : (X.append Y).Carrier →+ (X'.append Y').Carrier,
      ∀ a b, P (tmul X Y a b) = tmul X' Y' (F a) (G b) :=
  ⟨Expression.pairMap s F (fun r u => map_op_smul hF r u) G (map_smul hG),
    fun a b => Expression.pairMap_mul s F _ G _ a b,
    fun _ hP => ext_tmul fun a b => (hP a b).trans (Expression.pairMap_mul s F _ G _ a b).symm⟩

omit [AddSubgroupClass σ R] [GradedRing 𝒜] in
theorem exists_pair {X X' Y Y' : WordCat s 𝒜} (F : X.Carrier →+ X'.Carrier)
    (hF : F ∈ homSubgroup X X') (G : Y.Carrier →+ Y'.Carrier) (hG : G ∈ homSubgroup Y Y') :
    ∃ P : (X.append Y).Carrier →+ (X'.append Y').Carrier,
      (∀ a b, P (tmul X Y a b) = tmul X' Y' (F a) (G b)) ∧
        ∀ Q : (X.append Y).Carrier →+ (X'.append Y').Carrier,
          (∀ a b, Q (tmul X Y a b) = tmul X' Y' (F a) (G b)) → Q = P :=
  existsUnique_pair F hF G hG

/-- The map `F ⊗ G` of the sums of homogeneous bimodule maps `F` and `G`: the only additive map
that sends each `a ⊗ b` to `F a ⊗ G b`. -/
noncomputable def pair {X X' Y Y' : WordCat s 𝒜} (F : X.Carrier →+ X'.Carrier)
    (hF : F ∈ homSubgroup X X') (G : Y.Carrier →+ Y'.Carrier) (hG : G ∈ homSubgroup Y Y') :
    (X.append Y).Carrier →+ (X'.append Y').Carrier :=
  (exists_pair F hF G hG).choose

omit [AddSubgroupClass σ R] [GradedRing 𝒜] in
@[simp]
theorem pair_tmul {X X' Y Y' : WordCat s 𝒜} (F : X.Carrier →+ X'.Carrier)
    (hF : F ∈ homSubgroup X X') (G : Y.Carrier →+ Y'.Carrier) (hG : G ∈ homSubgroup Y Y')
    (a : X.Carrier) (b : Y.Carrier) :
    pair F hF G hG (tmul X Y a b) = tmul X' Y' (F a) (G b) :=
  (exists_pair F hF G hG).choose_spec.1 a b

/-- `F ⊗ G` has the sum of the degrees as degree. -/
theorem pair_mem_homDegree {X X' Y Y' : WordCat s 𝒜} {i j : ℤ} {F : X.Carrier →+ X'.Carrier}
    (hF : F ∈ homDegree X X' i) {G : Y.Carrier →+ Y'.Carrier} (hG : G ∈ homDegree Y Y' j) :
    pair F (mem_homSubgroup hF) G (mem_homSubgroup hG) ∈
      homDegree (X.append Y) (X'.append Y') (i + j) := by
  refine mem_homDegree.mpr ⟨fun r u => ?_, fun r u => ?_, fun d u hu => ?_⟩
  · refine Expression.concat_induction s X.word Y.word
      (p := fun u => pair F _ G _ (r • u) = r • pair F _ G _ u)
      (by simp only [smul_zero, map_zero])
      (fun _ _ h h' => by simp only [smul_add, map_add, h, h']) (fun a b => ?_) u
    show pair F _ G _ (r • tmul X Y a b) = r • pair F _ G _ (tmul X Y a b)
    rw [smul_tmul, pair_tmul, pair_tmul, smul_tmul, hF.1 r a]
  · refine Expression.concat_induction s X.word Y.word
      (p := fun u => pair F _ G _ (op r • u) = op r • pair F _ G _ u)
      (by simp only [smul_zero, map_zero])
      (fun _ _ h h' => by simp only [smul_add, map_add, h, h']) (fun a b => ?_) u
    show pair F _ G _ (op r • tmul X Y a b) = op r • pair F _ G _ (tmul X Y a b)
    rw [op_smul_tmul, pair_tmul, pair_tmul, op_smul_tmul, hG.2.1 r b]
  · simp only [piece, Expression.piece] at hu
    induction hu using AddSubgroup.closure_induction with
    | mem u hu =>
      obtain ⟨r, ρ, hr, hρ, rfl⟩ := hu
      obtain ⟨p, q, a, b, ha, hb, hpq, e⟩ := prod_slot_eq_tmul X Y r ρ hr Finset.univ
      rw [e, pair_tmul]
      have h := tmul_mem_piece ((mem_homDegree.mp hF).2.2 p a ha)
        ((mem_homDegree.mp hG).2.2 q b hb)
      have hd : (p + i) + (q + j) = d + (i + j) := by
        rw [hρ] at hpq
        simp only [List.length_append] at hpq
        push_cast at hpq
        linarith
      rwa [hd] at h
    | zero => rw [map_zero]; exact AddSubgroup.zero_mem _
    | add p q _ _ hp hq => rw [map_add]; exact AddSubgroup.add_mem _ hp hq
    | neg p _ hp => rw [map_neg]; exact AddSubgroup.neg_mem _ hp

theorem pair_mem_homSubgroup {X X' Y Y' : WordCat s 𝒜} (F : X.Carrier →+ X'.Carrier)
    (hF : F ∈ homSubgroup X X') (G : Y.Carrier →+ Y'.Carrier) (hG : G ∈ homSubgroup Y Y') :
    pair F hF G hG ∈ homSubgroup (X.append Y) (X'.append Y') := by
  suffices h : ∃ (hF' : F ∈ homSubgroup X X') (hG' : G ∈ homSubgroup Y Y'),
      pair F hF' G hG' ∈ homSubgroup (X.append Y) (X'.append Y') by
    obtain ⟨_, _, h⟩ := h
    exact h
  refine homSubgroup_induction (p := fun F => ∃ (hF' : F ∈ homSubgroup X X')
    (hG' : G ∈ homSubgroup Y Y'), pair F hF' G hG' ∈ homSubgroup (X.append Y) (X'.append Y'))
    (fun i F hF => ?_) ?_ ?_ hF
  · refine homSubgroup_induction (p := fun G => ∃ (hF' : F ∈ homSubgroup X X')
      (hG' : G ∈ homSubgroup Y Y'), pair F hF' G hG' ∈ homSubgroup (X.append Y) (X'.append Y'))
      (fun j G hG => ⟨mem_homSubgroup hF, mem_homSubgroup hG,
        mem_homSubgroup (pair_mem_homDegree hF hG)⟩) ?_ ?_ hG
    · refine ⟨mem_homSubgroup hF, zero_mem _, ?_⟩
      rw [show pair F (mem_homSubgroup hF) 0 (zero_mem _) = 0 from
        ext_tmul fun a b => by rw [pair_tmul]; simp [tmul]]
      exact zero_mem _
    · rintro G G' ⟨a, b, h⟩ ⟨a', b', h'⟩
      refine ⟨a, add_mem b b', ?_⟩
      rw [show pair F a (G + G') (add_mem b b') = pair F a G b + pair F a' G' b' from
        ext_tmul fun u v => by
          rw [AddMonoidHom.add_apply, pair_tmul, pair_tmul, pair_tmul]; simp [tmul, mul_add]]
      exact add_mem h h'
  · refine ⟨zero_mem _, hG, ?_⟩
    rw [show pair 0 (zero_mem _) G hG = 0 from ext_tmul fun a b => by rw [pair_tmul]; simp [tmul]]
    exact zero_mem _
  · rintro F F' ⟨a, b, h⟩ ⟨a', b', h'⟩
    refine ⟨add_mem a a', b, ?_⟩
    rw [show pair (F + F') (add_mem a a') G b = pair F a G b + pair F' a' G b' from
      ext_tmul fun u v => by
        rw [AddMonoidHom.add_apply, pair_tmul, pair_tmul, pair_tmul]; simp [tmul, add_mul]]
    exact add_mem h h'

/-- The tensor product of two morphisms. -/
noncomputable def tensorMap {X X' Y Y' : WordCat s 𝒜} (f : X ⟶ X') (g : Y ⟶ Y') :
    X.append Y ⟶ X'.append Y' :=
  ⟨_, pair_mem_homSubgroup f.1 f.2 g.1 g.2⟩

theorem toMap_tensorMap_tmul {X X' Y Y' : WordCat s 𝒜} (f : X ⟶ X') (g : Y ⟶ Y') (a : X.Carrier)
    (b : Y.Carrier) : toMap (tensorMap f g) (tmul X Y a b) = tmul X' Y' (toMap f a) (toMap g b) :=
  pair_tmul (toMap f) (toMap_mem f) (toMap g) (toMap_mem g) a b

noncomputable instance : MonoidalCategoryStruct (WordCat s 𝒜) where
  tensorObj := append
  tensorHom := tensorMap
  whiskerLeft X _ _ g := tensorMap (𝟙 X) g
  whiskerRight f Y := tensorMap f (𝟙 Y)
  tensorUnit := ([] : List ι)
  associator X Y Z := eqToIso (WordCat.ext (List.append_assoc X.word Y.word Z.word))
  leftUnitor X := eqToIso (WordCat.ext (List.nil_append X.word))
  rightUnitor X := eqToIso (WordCat.ext (List.append_nil X.word))

omit [AddSubgroupClass σ R] [GradedRing 𝒜] in
theorem toMap_eqToHom {X Y : WordCat s 𝒜} (h : X = Y) (u : X.Carrier) :
    toMap (eqToHom h) u =
      Expression.shiftHom s (Expression.isSegment_of_eq (congrArg WordCat.word h)) u := by
  subst h
  exact (Expression.shiftHom_self s _ u).symm

/-- Reading `(a ⊗ b) ⊗ c` in the word bracketed the other way gives `a ⊗ (b ⊗ c)`. -/
theorem toMap_associator_tmul (X Y Z : WordCat s 𝒜) (a : X.Carrier) (b : Y.Carrier)
    (c : Z.Carrier) :
    toMap (α_ X Y Z).hom (tmul (X.append Y) Z (tmul X Y a b) c) =
      tmul X (Y.append Z) a (tmul Y Z b c) := by
  refine (toMap_eqToHom (WordCat.ext (List.append_assoc X.word Y.word Z.word)) _).trans ?_
  simp only [tmul, Expression.inclLeft, Expression.inclRight, map_mul,
    Expression.shiftHom_shiftHom]
  rw [mul_assoc]
  refine congrArg₂ (· * ·) ?_ (congrArg₂ (· * ·) ?_ ?_)
  · exact congrArg (fun φ : Expression s X.word.get →+* _ => φ a)
      (Expression.shiftHom_congr s _ _ (by omega))
  · exact congrArg (fun φ : Expression s Y.word.get →+* _ => φ b)
      (Expression.shiftHom_congr s _ _ (by omega))
  · exact congrArg (fun φ : Expression s Z.word.get →+* _ => φ c)
      (Expression.shiftHom_congr s _ _ (by simp only [List.length_append]; omega))

omit [SetLike σ R] [AddSubgroupClass σ R] [GradedRing 𝒜] in
/-- An element of `B_∅` is an element of `R`. -/
theorem exists_slot_eq (a : (mk [] : WordCat s 𝒜).Carrier) :
    ∃ r, Expression.slot s _ 0 r = a := by
  have h : AddSubgroup.closure {z : Expression s ([] : List ι).get |
      ∃ r : Fin 1 → R, z = ∏ k, Expression.slot s _ k (r k)} ≤
      (Expression.slot s ([] : List ι).get 0).toAddMonoidHom.range := by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨r, rfl⟩
    exact ⟨r 0, (Fin.prod_univ_one fun k => Expression.slot s _ k (r k)).symm⟩
  exact h (Expression.closure_prod_slot s _ a)

theorem toMap_leftUnitor_tmul (X : WordCat s 𝒜) (r : R) (b : X.Carrier) :
    toMap (λ_ X).hom (tmul (mk []) X (Expression.slot s _ 0 r) b) = r • b := by
  refine (toMap_eqToHom (WordCat.ext (List.nil_append X.word)) _).trans ?_
  rw [Expression.smul_eq]
  simp only [tmul, Expression.inclLeft, Expression.inclRight, map_mul, Expression.shiftHom_slot,
    Expression.shiftHom_shiftHom]
  congr 1
  exact (congrArg (fun φ : Expression s X.word.get →+* _ => φ b)
    (Expression.shiftHom_congr s _ (Expression.isSegment_of_eq rfl) (by simp))).trans
      (Expression.shiftHom_self s _ b)

theorem toMap_rightUnitor_tmul (X : WordCat s 𝒜) (a : X.Carrier) (r : R) :
    toMap (ρ_ X).hom (tmul X (mk []) a (Expression.slot s _ 0 r)) = op r • a := by
  refine (toMap_eqToHom (WordCat.ext (List.append_nil X.word)) _).trans ?_
  rw [Expression.op_smul_eq, mul_comm]
  simp only [tmul, Expression.inclLeft, Expression.inclRight, map_mul, Expression.shiftHom_slot,
    Expression.shiftHom_shiftHom]
  congr 1
  · exact (congrArg (fun φ : Expression s X.word.get →+* _ => φ a)
      (Expression.shiftHom_congr s _ (Expression.isSegment_of_eq rfl) (by simp))).trans
        (Expression.shiftHom_self s _ a)
  · exact congrArg (fun k => Expression.slot s X.word.get k r) (Fin.ext (by simp))

theorem tensorMap_eqToHom {X X' Y Y' : WordCat s 𝒜} (h : X = X') (h' : Y = Y') :
    tensorMap (eqToHom h) (eqToHom h') = eqToHom (by rw [h, h']) := by
  subst h h'
  exact hom_ext (ext_tmul fun a b => toMap_tensorMap_tmul (𝟙 X) (𝟙 Y) a b)

theorem tensorHom_eq {X X' Y Y' : WordCat s 𝒜} (f : X ⟶ X') (g : Y ⟶ Y') :
    f ⊗ₘ g = tensorMap f g :=
  rfl

theorem associator_hom (X Y Z : WordCat s 𝒜) :
    (α_ X Y Z).hom = eqToHom (WordCat.ext (List.append_assoc X.word Y.word Z.word)) :=
  rfl

theorem leftUnitor_hom (X : WordCat s 𝒜) :
    (λ_ X).hom = eqToHom (WordCat.ext (List.nil_append X.word)) :=
  rfl

theorem rightUnitor_hom (X : WordCat s 𝒜) :
    (ρ_ X).hom = eqToHom (WordCat.ext (List.append_nil X.word)) :=
  rfl

theorem tensorMap_eqToHom_id {X X' Y : WordCat s 𝒜} (h : X = X') :
    tensorMap (eqToHom h) (𝟙 Y) = eqToHom (by rw [h]) :=
  tensorMap_eqToHom h (rfl : Y = Y)

theorem tensorMap_id_eqToHom {X Y Y' : WordCat s 𝒜} (h : Y = Y') :
    tensorMap (𝟙 X) (eqToHom h) = eqToHom (by rw [h]) :=
  tensorMap_eqToHom (rfl : X = X) h

theorem tensorMap_comp {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : WordCat s 𝒜} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂)
    (g₁ : Y₁ ⟶ Z₁) (g₂ : Y₂ ⟶ Z₂) :
    tensorMap f₁ f₂ ≫ tensorMap g₁ g₂ = tensorMap (f₁ ≫ g₁) (f₂ ≫ g₂) :=
  hom_ext (ext_tmul fun a b => by
    show toMap (tensorMap g₁ g₂) (toMap (tensorMap f₁ f₂) _) = toMap (tensorMap _ _) _
    simp [toMap_tensorMap_tmul])

theorem associator_naturality' {X₁ X₂ X₃ Y₁ Y₂ Y₃ : WordCat s 𝒜} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂)
    (f₃ : X₃ ⟶ Y₃) :
    tensorMap (tensorMap f₁ f₂) f₃ ≫ (α_ Y₁ Y₂ Y₃).hom =
      (α_ X₁ X₂ X₃).hom ≫ tensorMap f₁ (tensorMap f₂ f₃) :=
  hom_ext (ext_tmul fun u c => Expression.concat_induction s X₁.word X₂.word
    (p := fun u => toMap (tensorMap (tensorMap f₁ f₂) f₃ ≫ (α_ Y₁ Y₂ Y₃).hom)
        (tmul (X₁.append X₂) X₃ u c) =
      toMap ((α_ X₁ X₂ X₃).hom ≫ tensorMap f₁ (tensorMap f₂ f₃))
        (tmul (X₁.append X₂) X₃ u c))
    (by simp [tmul])
    (fun u u' h h' => by
      simp only [tmul, map_add, add_mul] at h h' ⊢
      rw [h, h'])
    (fun a b => by
      show toMap (α_ Y₁ Y₂ Y₃).hom (toMap (tensorMap (tensorMap f₁ f₂) f₃)
          (tmul (X₁.append X₂) X₃ (tmul X₁ X₂ a b) c)) =
        toMap (tensorMap f₁ (tensorMap f₂ f₃)) (toMap (α_ X₁ X₂ X₃).hom
          (tmul (X₁.append X₂) X₃ (tmul X₁ X₂ a b) c))
      rw [toMap_tensorMap_tmul, toMap_tensorMap_tmul, toMap_associator_tmul,
        toMap_associator_tmul, toMap_tensorMap_tmul, toMap_tensorMap_tmul]) u)

theorem leftUnitor_naturality' {X Y : WordCat s 𝒜} (f : X ⟶ Y) :
    tensorMap (𝟙 (𝟙_ (WordCat s 𝒜))) f ≫ (λ_ Y).hom = (λ_ X).hom ≫ f :=
  hom_ext (ext_tmul fun a b => by
    obtain ⟨r, rfl⟩ := exists_slot_eq a
    show toMap (λ_ Y).hom (toMap (tensorMap (𝟙 _) f) (tmul (mk []) X _ b)) =
      toMap f (toMap (λ_ X).hom (tmul (mk []) X _ b))
    refine (congrArg (toMap (λ_ Y).hom)
      (toMap_tensorMap_tmul (𝟙 (mk [] : WordCat s 𝒜)) f _ b)).trans ?_
    rw [toMap_leftUnitor_tmul, map_smul (toMap_mem f)]
    exact toMap_leftUnitor_tmul Y r _)

theorem rightUnitor_naturality' {X Y : WordCat s 𝒜} (f : X ⟶ Y) :
    tensorMap f (𝟙 (𝟙_ (WordCat s 𝒜))) ≫ (ρ_ Y).hom = (ρ_ X).hom ≫ f :=
  hom_ext (ext_tmul fun a b => by
    obtain ⟨r, rfl⟩ := exists_slot_eq b
    show toMap (ρ_ Y).hom (toMap (tensorMap f (𝟙 _)) (tmul X (mk []) a _)) =
      toMap f (toMap (ρ_ X).hom (tmul X (mk []) a _))
    refine (congrArg (toMap (ρ_ Y).hom)
      (toMap_tensorMap_tmul f (𝟙 (mk [] : WordCat s 𝒜)) a _)).trans ?_
    rw [toMap_rightUnitor_tmul, map_op_smul (toMap_mem f)]
    exact toMap_rightUnitor_tmul Y _ r)

/-- The monoidal structure: tensor over `R`, concatenation of the words. -/
noncomputable instance : MonoidalCategory (WordCat s 𝒜) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun X Y => tensorMap_eqToHom (rfl : X = X) (rfl : Y = Y))
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := tensorMap_comp)
    (associator_naturality := associator_naturality')
    (leftUnitor_naturality := leftUnitor_naturality')
    (rightUnitor_naturality := rightUnitor_naturality')
    (pentagon := fun W X Y Z => by
      simp only [tensorHom_eq, associator_hom, tensorMap_eqToHom_id, tensorMap_id_eqToHom]
      simp)
    (triangle := fun X Y => by
      simp only [tensorHom_eq, associator_hom, leftUnitor_hom, rightUnitor_hom,
        tensorMap_eqToHom_id, tensorMap_id_eqToHom, eqToHom_trans])

theorem tensorMap_add_right {X X' Y Y' : WordCat s 𝒜} (f : X ⟶ X') (g g' : Y ⟶ Y') :
    tensorMap f (g + g') = tensorMap f g + tensorMap f g' :=
  hom_ext (ext_tmul fun a b => by
    show toMap (tensorMap f (g + g')) _ =
      toMap (tensorMap f g) (tmul X Y a b) + toMap (tensorMap f g') (tmul X Y a b)
    rw [toMap_tensorMap_tmul, toMap_tensorMap_tmul, toMap_tensorMap_tmul]
    show tmul X' Y' (toMap f a) (toMap g b + toMap g' b) = _
    simp [tmul, mul_add])

theorem tensorMap_add_left {X X' Y Y' : WordCat s 𝒜} (f f' : X ⟶ X') (g : Y ⟶ Y') :
    tensorMap (f + f') g = tensorMap f g + tensorMap f' g :=
  hom_ext (ext_tmul fun a b => by
    show toMap (tensorMap (f + f') g) _ =
      toMap (tensorMap f g) (tmul X Y a b) + toMap (tensorMap f' g) (tmul X Y a b)
    rw [toMap_tensorMap_tmul, toMap_tensorMap_tmul, toMap_tensorMap_tmul]
    show tmul X' Y' (toMap f a + toMap f' a) (toMap g b) = _
    simp [tmul, add_mul])

/-- The tensor product of maps is biadditive. -/
instance : MonoidalPreadditive (WordCat s 𝒜) where
  whiskerLeft_zero {X Y Z} := by
    show tensorMap (𝟙 X) (0 : Y ⟶ Z) = 0
    exact add_eq_left.mp ((tensorMap_add_right (𝟙 X) 0 0).symm.trans (by rw [add_zero]))
  zero_whiskerRight {X Y Z} := by
    show tensorMap (0 : Y ⟶ Z) (𝟙 X) = 0
    exact add_eq_left.mp ((tensorMap_add_left 0 0 (𝟙 X)).symm.trans (by rw [add_zero]))
  whiskerLeft_add {X _ _} f g := tensorMap_add_right (𝟙 X) f g
  add_whiskerRight {X _ _} f g := tensorMap_add_left f g (𝟙 X)

/-- The homogeneous parts of a morphism are unique: the morphisms are the direct sum over all
degrees. -/
theorem coe_homDegree_injective (hs : ∀ i e, ∀ r ∈ 𝒜 e, s i r ∈ 𝒜 e) (X Y : WordCat s 𝒜) :
    Function.Injective (DirectSum.coeAddMonoidHom fun n => homDegree X Y n) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro z hz
  refine DirectSum.ext (β := fun n => homDegree X Y n) fun n => ?_
  refine Subtype.ext (AddMonoidHom.ext fun u => ?_)
  obtain ⟨w, rfl⟩ := (X.isInternal_piece hs).2 u
  induction w using DirectSum.induction_on with
  | zero => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | of d a =>
    rw [DirectSum.coeAddMonoidHom_of]
    have key : ∀ z : DirectSum ℤ fun n => homDegree X Y n, ∀ n,
        (Expression.expand s Y.word.get 𝒜 hs
          (DirectSum.coeAddMonoidHom (fun n => homDegree X Y n) z a)).coeff
            (d + n + Y.word.length) = (z n : X.Carrier →+ Y.Carrier) a := by
      intro z n
      induction z using DirectSum.induction_on with
      | zero => simp
      | add p q hp hq => simp [map_add, hp, hq]
      | of e g =>
        rw [DirectSum.coeAddMonoidHom_of,
          Expression.expand_of_mem s _ 𝒜 hs ((mem_homDegree.mp g.2).2.2 d a a.2)]
        rcases eq_or_ne e n with rfl | he
        · simp
        · simp [DirectSum.of_eq_of_ne _ _ _ he.symm, he]
    have h := key z n
    rw [hz, AddMonoidHom.zero_apply, map_zero] at h
    simpa using h.symm

section Linear

variable {k : Type*} [CommRing k] [Algebra k R] {𝒜' : ℤ → Submodule k R} [GradedAlgebra 𝒜']

/-- A scalar of `k` times a map of degree `n` has degree `n`. -/
theorem scalar_mem_homDegree {X Y : WordCat s 𝒜'} {n : ℤ} (c : k) {f : X.Carrier →+ Y.Carrier}
    (hf : f ∈ homDegree X Y n) :
    (DistribSMul.toAddMonoidHom Y.Carrier (algebraMap k R c)).comp f ∈ homDegree X Y n :=
  mem_homDegree.mpr ⟨fun r u => by
      show algebraMap k R c • f (r • u) = r • algebraMap k R c • f u
      rw [hf.1 r u, smul_comm],
    fun r u => by
      show algebraMap k R c • f (op r • u) = op r • algebraMap k R c • f u
      rw [hf.2.1 r u, smul_comm],
    fun d u hu => by
      show algebraMap k R c • f u ∈ _
      rw [Expression.smul_eq]
      exact Expression.mul_mem_piece s _ 𝒜' (i := 0 - Y.word.length) (j := d + n)
        (by omega)
        (Expression.slot_mem_piece s _ 𝒜' _ (SetLike.algebraMap_mem_graded 𝒜' c))
        ((mem_homDegree.mp hf).2.2 d u hu)⟩

/-- A scalar of `k` times a morphism is a morphism. -/
theorem scalar_mem_homSubgroup {X Y : WordCat s 𝒜'} (c : k) {f : X.Carrier →+ Y.Carrier}
    (hf : f ∈ homSubgroup X Y) :
    (DistribSMul.toAddMonoidHom Y.Carrier (algebraMap k R c)).comp f ∈ homSubgroup X Y :=
  homSubgroup_induction
    (p := fun f =>
      (DistribSMul.toAddMonoidHom Y.Carrier (algebraMap k R c)).comp f ∈ homSubgroup X Y)
    (fun n f hf => mem_homSubgroup (n := n) (scalar_mem_homDegree c hf))
    (by rw [AddMonoidHom.comp_zero]; exact zero_mem _)
    (fun f g h h' => by rw [AddMonoidHom.comp_add]; exact add_mem h h') hf

omit [GradedAlgebra 𝒜'] in
/-- Multiplication of a morphism by a scalar of `k`. -/
theorem scalar_laws {X Y : WordCat s 𝒜'} (a b : k) (f g : X.Carrier →+ Y.Carrier) (u : X.Carrier) :
    algebraMap k R 1 • f u = f u ∧
      algebraMap k R (a * b) • f u = algebraMap k R a • algebraMap k R b • f u ∧
        algebraMap k R (a + b) • f u = algebraMap k R a • f u + algebraMap k R b • f u ∧
          algebraMap k R 0 • f u = 0 ∧
            algebraMap k R a • (f + g) u = algebraMap k R a • f u + algebraMap k R a • g u :=
  ⟨by rw [map_one, one_smul], by rw [map_mul, mul_smul], by rw [map_add, add_smul],
    by rw [map_zero, zero_smul], smul_add _ _ _⟩

noncomputable instance (X Y : WordCat s 𝒜') : Module k (X ⟶ Y) where
  smul c f := ⟨_, scalar_mem_homSubgroup c f.2⟩
  one_smul f := hom_ext <| AddMonoidHom.ext fun u => (scalar_laws 1 1 f.1 f.1 u).1
  mul_smul a b f := hom_ext <| AddMonoidHom.ext fun u => (scalar_laws a b f.1 f.1 u).2.1
  smul_zero a := hom_ext <| AddMonoidHom.ext fun _ => smul_zero (algebraMap k R a)
  smul_add a f g := hom_ext <| AddMonoidHom.ext fun u => (scalar_laws a a f.1 g.1 u).2.2.2.2
  add_smul a b f := hom_ext <| AddMonoidHom.ext fun u => (scalar_laws a b f.1 f.1 u).2.2.1
  zero_smul f := hom_ext <| AddMonoidHom.ext fun u => (scalar_laws 0 0 f.1 f.1 u).2.2.2.1

noncomputable instance : Linear k (WordCat s 𝒜') where
  smul_comp _ _ Z c f g := hom_ext (AddMonoidHom.ext fun u =>
    by
      show toMap g (algebraMap k R c • toMap f u) = algebraMap k R c • toMap g (toMap f u)
      exact map_smul (toMap_mem g) (algebraMap k R c) (toMap f u))
  comp_smul _ _ _ _ _ _ := rfl

/-- The tensor product of maps is linear in each of them over the scalars, for letters that fix
the scalars. -/
theorem monoidalLinear (hk : ∀ i c, s i (algebraMap k R c) = algebraMap k R c) :
    MonoidalLinear k (WordCat s 𝒜') where
  whiskerLeft_smul X {Y Z} c f := hom_ext (ext_tmul fun a b => by
    show toMap (tensorMap (𝟙 X) (c • f)) _ =
      algebraMap k R c • toMap (tensorMap (𝟙 X) f) (tmul X Y a b)
    rw [toMap_tensorMap_tmul, toMap_tensorMap_tmul, toMap_id]
    show tmul X Z a (algebraMap k R c • toMap f b) = algebraMap k R c • tmul X Z a (toMap f b)
    rw [smul_tmul, smul_eq_op_smul X _ fun i => hk i c, tmul_balanced])
  smul_whiskerRight c {Y Z} f X := hom_ext (ext_tmul fun a b => by
    show toMap (tensorMap (c • f) (𝟙 X)) _ =
      algebraMap k R c • toMap (tensorMap f (𝟙 X)) (tmul Y X a b)
    rw [toMap_tensorMap_tmul, toMap_tensorMap_tmul, toMap_id]
    show tmul Z X (algebraMap k R c • toMap f a) b = algebraMap k R c • tmul Z X (toMap f a) b
    rw [smul_tmul])

/-- The morphisms of degree `n`. -/
noncomputable def homGrading (X Y : WordCat s 𝒜') (n : ℤ) : Submodule k (X ⟶ Y) where
  carrier := {f | f.1 ∈ homDegree X Y n}
  zero_mem' := (homDegree X Y n).zero_mem
  add_mem' hf hg := (homDegree X Y n).add_mem hf hg
  smul_mem' c _ hf := scalar_mem_homDegree c hf

theorem mem_homGrading {X Y : WordCat s 𝒜'} {n : ℤ} {f : X ⟶ Y} :
    f ∈ homGrading (k := k) X Y n ↔ toMap f ∈ homDegree X Y n :=
  Iff.rfl

/-- The morphisms are the direct sum over all integers of the morphisms of each degree. -/
theorem isInternal_homGrading (hs : ∀ i e, ∀ r ∈ 𝒜' e, s i r ∈ 𝒜' e) (X Y : WordCat s 𝒜') :
    DirectSum.IsInternal (homGrading X Y) := by
  classical
  have hcoe : ∀ z : DirectSum ℤ fun n => homGrading X Y n,
      toMap (DirectSum.coeAddMonoidHom (homGrading X Y) z) =
        DirectSum.coeAddMonoidHom (fun n => homDegree X Y n)
          (DirectSum.map (fun n => (AddMonoidHom.mk' (fun f => ⟨toMap f.1, mem_homGrading.mp f.2⟩) fun _ _ => rfl :
            homGrading X Y n →+ homDegree X Y n)) z) := by
    intro z
    induction z using DirectSum.induction_on with
    | zero => simp only [map_zero]; rfl
    | add p q hp hq => simp only [map_add]; rw [← hp, ← hq]; rfl
    | of n f => rw [DirectSum.map_of, DirectSum.coeAddMonoidHom_of, DirectSum.coeAddMonoidHom_of]; rfl
  refine ⟨fun z z' h => ?_, fun f => ?_⟩
  · have h1 := congrArg toMap h
    rw [hcoe, hcoe] at h1
    refine DFunLike.ext _ _ fun n => Subtype.ext (Subtype.ext ?_)
    have h2 := DFunLike.congr_fun (coe_homDegree_injective hs X Y h1) n
    rw [DirectSum.map_apply, DirectSum.map_apply] at h2
    exact congrArg (fun q : homDegree X Y n => q.1) h2
  · obtain ⟨g, hg⟩ := f
    obtain ⟨_, h⟩ := homSubgroup_induction (p := fun g => ∃ hg : g ∈ homSubgroup X Y,
      ∃ z, DirectSum.coeAddMonoidHom (homGrading X Y) z = ⟨g, hg⟩)
      (fun n g hg => ⟨mem_homSubgroup hg, DirectSum.of _ n ⟨ofMap g (mem_homSubgroup hg), mem_homGrading.mpr hg⟩,
        DirectSum.coeAddMonoidHom_of _ _ _⟩)
      ⟨zero_mem _, 0, map_zero _⟩
      (fun g g' ⟨hg, z, hz⟩ ⟨hg', z', hz'⟩ => ⟨add_mem hg hg', z + z',
        (map_add _ _ _).trans (congrArg₂ (· + ·) hz hz')⟩) hg
    exact h

theorem homGrading_laws :
    (∀ X : WordCat s 𝒜', 𝟙 X ∈ homGrading X X 0) ∧
      (∀ (X Y Z : WordCat s 𝒜') (m n : ℤ) (f : X ⟶ Y) (g : Y ⟶ Z), f ∈ homGrading X Y m →
        g ∈ homGrading Y Z n → f ≫ g ∈ homGrading X Z (m + n)) ∧
      ∀ (X X' Y Y' : WordCat s 𝒜') (m n : ℤ) (f : X ⟶ X') (g : Y ⟶ Y'),
        f ∈ homGrading X X' m → g ∈ homGrading Y Y' n →
          f ⊗ₘ g ∈ homGrading (X ⊗ Y) (X' ⊗ Y') (m + n) :=
  ⟨fun X => mem_homGrading.mpr (id_mem_homDegree X),
    fun _ _ _ _ _ _ _ hf hg => mem_homGrading.mpr
      (comp_mem_homDegree (mem_homGrading.mp hf) (mem_homGrading.mp hg)),
    fun _ _ _ _ _ _ _ _ hf hg => mem_homGrading.mpr
      (pair_mem_homDegree (mem_homGrading.mp hf) (mem_homGrading.mp hg))⟩

end Linear

end WordCat

/-- The graded bimodule `B_w = B_{s_1} ⊗_R ⋯ ⊗_R B_{s_n}` of a word, for letters that preserve
the degrees. -/
noncomputable def WordCat.bimod {R : Type u} [CommRing R] {ι : Type*} {s : ι → R →+* R}
    {σ : Type*} [SetLike σ R] [AddSubgroupClass σ R] {𝒜 : ℤ → σ} [GradedRing 𝒜]
    (hs : ∀ i e, ∀ r ∈ 𝒜 e, s i r ∈ 𝒜 e) (X : WordCat s 𝒜) : GradedBimodCat 𝒜 where
  carrier := X.Carrier
  piece := X.piece
  isGrading := by
    refine ⟨X.isInternal_piece hs, fun {i j r u} hr hu => ?_, fun {i j r u} hr hu => ?_⟩
    · exact Expression.mul_mem_piece s _ 𝒜 (by ring)
        (Expression.slot_mem_piece s X.word.get 𝒜 0 hr) hu
    · exact Expression.mul_mem_piece s _ 𝒜 (by ring)
        (Expression.slot_mem_piece s X.word.get 𝒜 (Fin.last _) hr) hu

section Realization

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [AddCommGroup h]
  [Module k h] [Module.Free k h] [Module.Finite k h] (P : M.Realization k h)
  {W : Type*} [Group W] (cs : CoxeterSystem M W)

/-- The simple reflections preserve the degrees, so each `B_w` is graded by its pieces. -/
theorem simpleReflection_mem_doubledIntGrading (i : B) (e : ℤ) :
    ∀ r ∈ SymmetricAlgebra.doubledIntGrading k (Module.Dual k h) e,
      simpleReflection P cs i r ∈ SymmetricAlgebra.doubledIntGrading k (Module.Dual k h) e :=
  fun r hr => P.polynomialAction_mem_doubledIntGrading cs (cs.simple i) e r hr

theorem simpleReflection_algebraMap (i : B) (c : k) :
    simpleReflection P cs i (algebraMap k _ c) = algebraMap k _ c :=
  AlgHomClass.commutes (P.polynomialAction cs (cs.simple i)) c

/-- The category `BSBim` of Bott–Samelson bimodules of a realization of a Coxeter system over a
commutative ring `k`, bundled with its structure. With `R` the symmetric algebra of the dual of
`h`, graded with the linear forms in degree two, an object is a word `w = (s_1, …, s_n)` in the
simple reflections, standing for the graded bimodule `B_w = B_{s_1} ⊗_R ⋯ ⊗_R B_{s_n}`,
`B_s = R ⊗ R (1)` over the invariants of `s`: it is `R ⊗ R ⊗ ⋯ ⊗ R` with the `j`-th sign over
the invariants of `s_j`, shifted by `n` (`BottSamelsonBimodule.WordCat.bimod`). A morphism is a
map of bimodules that is a finite sum of maps of various degrees, a map of degree `n` carrying
degree `i` to degree `i + n`. The maps of each degree are `k`-submodules, the last component of
the bundle, and the morphisms are their direct sum; identities have degree `0`, composition and
tensor product are bilinear and add degrees. The category is monoidal: `w ⊗ v = w ++ v`, the unit
is the empty word, `B_∅ = R`, and maps are tensored over `R`.

See more: elias-williamson-soergel-calculus p.4
See more: elias-williamson-soergel-calculus p.25
See more: elias-williamson-soergel-calculus p.4
Convention: the objects are the expressions, each standing for its bimodule, an equivalent form of the full subcategory on all `B_w`; the associators and unitors are the equalities of words. -/
noncomputable def BSBim :
    Bundled fun C : Type _ => (_ : Category C) ×' (_ : Preadditive C) ×' (_ : Linear k C) ×'
      (_ : MonoidalCategory C) ×' (_ : MonoidalPreadditive C) ×' (_ : MonoidalLinear k C) ×'
      (deg : ∀ X Y : C, ℤ → Submodule k (X ⟶ Y)) ×'
      ((∀ X Y, DirectSum.IsInternal (deg X Y)) ∧ (∀ X, 𝟙 X ∈ deg X X 0) ∧
        (∀ (X Y Z : C) (m n : ℤ) (f : X ⟶ Y) (g : Y ⟶ Z), f ∈ deg X Y m → g ∈ deg Y Z n →
          f ≫ g ∈ deg X Z (m + n)) ∧
        ∀ (X X' Y Y' : C) (m n : ℤ) (f : X ⟶ X') (g : Y ⟶ Y'), f ∈ deg X X' m →
          g ∈ deg Y Y' n → f ⊗ₘ g ∈ deg (X ⊗ Y) (X' ⊗ Y') (m + n)) :=
  ⟨WordCat (simpleReflection P cs) (SymmetricAlgebra.doubledIntGrading k (Module.Dual k h)),
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    WordCat.monoidalLinear (simpleReflection_algebraMap P cs), WordCat.homGrading,
    WordCat.isInternal_homGrading (simpleReflection_mem_doubledIntGrading P cs),
    WordCat.homGrading_laws⟩

namespace BSBim

noncomputable instance category : Category (BSBim P cs) :=
  (BSBim P cs).str.1

noncomputable instance preadditive : Preadditive (BSBim P cs) :=
  (BSBim P cs).str.2.1

noncomputable instance linear : Linear k (BSBim P cs) :=
  (BSBim P cs).str.2.2.1

noncomputable instance monoidalCategory : MonoidalCategory (BSBim P cs) :=
  (BSBim P cs).str.2.2.2.1

/-- The morphisms of degree `n`. -/
noncomputable def degree (X Y : BSBim P cs) (n : ℤ) : Submodule k (X ⟶ Y) :=
  (BSBim P cs).str.2.2.2.2.2.2.1 X Y n

/-- The object of a word. -/
noncomputable def obj (w : List B) : (BSBim P cs : Type _) :=
  w

end BSBim

end Realization

end BottSamelsonBimodule
