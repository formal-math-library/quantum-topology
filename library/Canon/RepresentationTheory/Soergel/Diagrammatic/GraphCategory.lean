import Canon.RepresentationTheory.Soergel.Diagrammatic.BottSamelsonCategory.Composition
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# The category of graphs of the Soergel calculus

The diagrammatic category of a realization with all its morphisms, homogeneous or not: the objects
are the colour sequences, a morphism is a linear combination of graphs modulo the relations of the
calculus, composition stacks graphs and the tensor product juxtaposes them. The category with
shifted objects `B_w(n)` and homogeneous morphisms is `DiagrammaticBottSamelsonCategory`.

## Main definitions

* `ComplementaryLemmas.GraphCategory`: the category, with its strict monoidal and its linear structure.
* `ComplementaryLemmas.GraphCategory.graph`: the morphism given by a linear combination of graphs.
-/

noncomputable section

open Module CategoryTheory MonoidalCategory CoxeterMatrix.Realization

universe u v w

namespace ComplementaryLemmas

variable {B : Type u} {M : CoxeterMatrix B} {k : Type v} {h : Type w} [CommRing k]
  [AddCommGroup h] [Module k h] [Module.Free k h] [Module.Finite k h]

/-- The category of graphs of the Soergel calculus of a realization `P` of a Coxeter system, over a
domain: its objects are the colour sequences, and the morphisms from `x` to `y` are the linear
combinations of graphs from `x` to `y`, of any degrees, modulo the relations. It has neither
grading shifts nor direct sums nor direct summands.
See more: Elias–Williamson, *Soergel calculus*, Definition 5.2.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, Definition 3.8. -/
structure GraphCategory (P : M.Realization k h) {W : Type*} [Group W]
    (cs : CoxeterSystem M W) : Type (max u v w) where
  /-- The colour sequence. -/
  word : List B

namespace GraphCategory

variable {P : M.Realization k h} {W : Type*} [Group W] {cs : CoxeterSystem M W} {x y z : List B}

variable (P) in
/-- The linear combinations of graphs from `x` to `y`, of any degrees. -/
def combinations (x y : List B) : Submodule k P.LayerAlgebra := ⨆ n : ℤ, P.graphCombinations x y n

theorem mem_combinations {n : ℤ} {c : P.LayerAlgebra} (hc : c ∈ P.graphCombinations x y n) :
    c ∈ combinations P x y :=
  Submodule.mem_iSup_of_mem n hc

theorem one_mem_combinations (x : List B) : (1 : P.LayerAlgebra) ∈ combinations P x x :=
  mem_combinations (one_mem_graphCombinations x)

theorem mul_mem_combinations {c d : P.LayerAlgebra} (hc : c ∈ combinations P x y)
    (hd : d ∈ combinations P y z) : c * d ∈ combinations P x z := by
  induction hc using Submodule.iSup_induction' with
  | zero => rw [zero_mul]; exact zero_mem _
  | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
  | mem m c hc =>
    induction hd using Submodule.iSup_induction' with
    | zero => rw [mul_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
    | mem n d hd => exact mem_combinations (mul_mem_graphCombinations hc hd rfl)

theorem whisker_mem_combinations (l r : List B) {c : P.LayerAlgebra} (hc : c ∈ combinations P x y) :
    whisker l r c ∈ combinations P (l ++ (x ++ r)) (l ++ (y ++ r)) := by
  induction hc using Submodule.iSup_induction' with
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mem n c hc => exact mem_combinations (whisker_mem_graphCombinations l r hc)

variable [IsDomain k]

variable (P cs) in
/-- The consequences of the relations between the colour sequences `x` and `y`, of any degrees. -/
def consequences (x y : List B) : Submodule k P.LayerAlgebra :=
  ⨆ n : ℤ, P.relationCombinations cs x y n

theorem mem_consequences {n : ℤ} {c : P.LayerAlgebra} (hc : c ∈ P.relationCombinations cs x y n) :
    c ∈ consequences P cs x y :=
  Submodule.mem_iSup_of_mem n hc

theorem mul_mem_consequences_left {c d : P.LayerAlgebra} (hc : c ∈ combinations P x y)
    (hd : d ∈ consequences P cs y z) : c * d ∈ consequences P cs x z := by
  induction hc using Submodule.iSup_induction' with
  | zero => rw [zero_mul]; exact zero_mem _
  | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
  | mem m c hc =>
    induction hd using Submodule.iSup_induction' with
    | zero => rw [mul_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
    | mem n d hd => exact mem_consequences (mul_mem_relationCombinations_left hc hd rfl)

theorem mul_mem_consequences_right {c d : P.LayerAlgebra} (hc : c ∈ consequences P cs x y)
    (hd : d ∈ combinations P y z) : c * d ∈ consequences P cs x z := by
  induction hc using Submodule.iSup_induction' with
  | zero => rw [zero_mul]; exact zero_mem _
  | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
  | mem m c hc =>
    induction hd using Submodule.iSup_induction' with
    | zero => rw [mul_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
    | mem n d hd => exact mem_consequences (mul_mem_relationCombinations_right hc hd rfl)

theorem whisker_mem_consequences (l r : List B) {c : P.LayerAlgebra}
    (hc : c ∈ consequences P cs x y) :
    whisker l r c ∈ consequences P cs (l ++ (x ++ r)) (l ++ (y ++ r)) := by
  induction hc using Submodule.iSup_induction' with
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mem n c hc => exact mem_consequences (whisker_mem_relationCombinations l r hc)

/-- Two combinations of graphs side by side may be slid past each other. -/
theorem interchange_mem_consequences {x' y' : List B} {c d : P.LayerAlgebra}
    (hc : c ∈ combinations P x x') (hd : d ∈ combinations P y y') :
    whisker [] y c * whisker x' [] d - whisker x [] d * whisker [] y' c ∈
      consequences P cs (x ++ y) (x' ++ y') := by
  induction hc using Submodule.iSup_induction' with
  | zero => simp
  | add a b _ _ ha hb =>
    simp only [map_add, add_mul, mul_add]
    rw [add_sub_add_comm]
    exact add_mem ha hb
  | mem m c hc =>
    induction hd using Submodule.iSup_induction' with
    | zero => simp
    | add a b _ _ ha hb =>
      simp only [map_add, add_mul, mul_add]
      rw [add_sub_add_comm]
      exact add_mem ha hb
    | mem n d hd => exact mem_consequences (interchange_mem_relationCombinations hc hd rfl)

/-! ### Combinations of graphs modulo the relations -/

variable (P cs) in
/-- The linear combinations of graphs from `x` to `y` modulo the relations. -/
abbrev Graphs (x y : List B) : Type (max u v w) :=
  combinations P x y ⧸ (consequences P cs x y).comap (combinations P x y).subtype

variable (cs) in
/-- The class of a combination of graphs. -/
def Graphs.mk (c : P.LayerAlgebra) (hc : c ∈ combinations P x y) : Graphs P cs x y :=
  Submodule.Quotient.mk ⟨c, hc⟩

theorem Graphs.exists_mk (f : Graphs P cs x y) :
    ∃ (c : P.LayerAlgebra) (hc : c ∈ combinations P x y), Graphs.mk cs c hc = f := by
  obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ f
  exact ⟨c, hc, rfl⟩

theorem Graphs.mk_eq_mk_iff {c d : P.LayerAlgebra} {hc : c ∈ combinations P x y}
    {hd : d ∈ combinations P x y} :
    Graphs.mk cs c hc = Graphs.mk cs d hd ↔ c - d ∈ consequences P cs x y := by
  rw [Graphs.mk, Graphs.mk, Submodule.Quotient.eq]
  rfl

theorem Graphs.mk_congr {c d : P.LayerAlgebra} {hc : c ∈ combinations P x y}
    {hd : d ∈ combinations P x y} (h : c = d) : Graphs.mk cs c hc = Graphs.mk cs d hd := by
  subst h; rfl

/-- Stacking two combinations of graphs and taking the class. -/
def stackAux : combinations P y z →ₗ[k] combinations P x y →ₗ[k] Graphs P cs x z :=
  LinearMap.mk₂ k (fun d c => Graphs.mk cs (c.1 * d.1) (mul_mem_combinations c.2 d.2))
    (fun a b c => congrArg Submodule.Quotient.mk (Subtype.ext (mul_add c.1 a.1 b.1)))
    (fun t a c => congrArg Submodule.Quotient.mk (Subtype.ext (mul_smul_comm t c.1 a.1)))
    (fun d a b => congrArg Submodule.Quotient.mk (Subtype.ext (add_mul a.1 b.1 d.1)))
    (fun t d a => congrArg Submodule.Quotient.mk (Subtype.ext (smul_mul_assoc t a.1 d.1)))

/-- Stacking, the second argument on top. -/
def stack (f : Graphs P cs x y) (g : Graphs P cs y z) : Graphs P cs x z :=
  Submodule.liftQ _
    (Submodule.liftQ _ stackAux fun _ hd => LinearMap.ext fun c =>
      (Submodule.Quotient.mk_eq_zero _).2 (mul_mem_consequences_left c.2 hd)).flip
    (fun _ hc => Submodule.linearMap_qext _ <| LinearMap.ext fun d =>
      (Submodule.Quotient.mk_eq_zero _).2 (mul_mem_consequences_right hc d.2)) f g

/-- Placing the strands `l` on the left. -/
def strandsLeft (l : List B) (f : Graphs P cs x y) : Graphs P cs (l ++ x) (l ++ y) :=
  Submodule.mapQ _ _
    ((whisker l []).toLinearMap.restrict fun _ hc => by simpa using whisker_mem_combinations l [] hc)
    (fun _ hc => by simpa using whisker_mem_consequences l [] hc) f

/-- Placing the strands `r` on the right. -/
def strandsRight (r : List B) (f : Graphs P cs x y) : Graphs P cs (x ++ r) (y ++ r) :=
  Submodule.mapQ _ _
    ((whisker [] r).toLinearMap.restrict fun _ hc => whisker_mem_combinations [] r hc)
    (fun _ hc => whisker_mem_consequences [] r hc) f

/-! ### The category -/

/-- Morphisms are combinations of graphs modulo the relations, and composition is stacking.
See more: Elias–Williamson, *Soergel calculus*, Definition 5.2. -/
instance category : Category.{max u v w} (GraphCategory P cs) where
  Hom X Y := Graphs P cs X.word Y.word
  id X := Graphs.mk cs 1 (one_mem_combinations X.word)
  comp f g := stack f g
  id_comp f := by
    obtain ⟨c, hc, rfl⟩ := Graphs.exists_mk f
    exact Graphs.mk_congr (one_mul c)
  comp_id f := by
    obtain ⟨c, hc, rfl⟩ := Graphs.exists_mk f
    exact Graphs.mk_congr (mul_one c)
  assoc f g j := by
    obtain ⟨c, hc, rfl⟩ := Graphs.exists_mk f
    obtain ⟨d, hd, rfl⟩ := Graphs.exists_mk g
    obtain ⟨e, he, rfl⟩ := Graphs.exists_mk j
    exact Graphs.mk_congr (mul_assoc c d e)

/-- The morphism given by a linear combination of graphs. -/
def graph (X Y : GraphCategory P cs) (c : P.LayerAlgebra) (hc : c ∈ combinations P X.word Y.word) :
    X ⟶ Y :=
  Graphs.mk cs c hc

theorem exists_graph {X Y : GraphCategory P cs} (f : X ⟶ Y) : ∃ c hc, graph X Y c hc = f :=
  Graphs.exists_mk f

/-- Two combinations of graphs are the same morphism exactly if their difference is a consequence
of the relations. -/
theorem graph_eq_graph_iff {X Y : GraphCategory P cs} {c d : P.LayerAlgebra}
    {hc : c ∈ combinations P X.word Y.word} {hd : d ∈ combinations P X.word Y.word} :
    graph X Y c hc = graph X Y d hd ↔ c - d ∈ consequences P cs X.word Y.word :=
  Graphs.mk_eq_mk_iff

theorem graph_congr {X Y : GraphCategory P cs} {c d : P.LayerAlgebra}
    {hc : c ∈ combinations P X.word Y.word} {hd : d ∈ combinations P X.word Y.word} (h : c = d) :
    graph X Y c hc = graph X Y d hd :=
  Graphs.mk_congr h

theorem id_eq (X : GraphCategory P cs) : 𝟙 X = graph X X 1 (one_mem_combinations X.word) :=
  graph_congr rfl

theorem graph_comp {X Y Z : GraphCategory P cs} (c d : P.LayerAlgebra)
    (hc : c ∈ combinations P X.word Y.word) (hd : d ∈ combinations P Y.word Z.word) :
    graph X Y c hc ≫ graph Y Z d hd = graph X Z (c * d) (mul_mem_combinations hc hd) :=
  graph_congr (X := X) (Y := Z) rfl

theorem eqToHom_eq {X Y : GraphCategory P cs} (e : X = Y) :
    eqToHom e = graph X Y 1 (by subst e; exact one_mem_combinations X.word) := by
  subst e; rfl

instance homAddCommGroup (X Y : GraphCategory P cs) : AddCommGroup (X ⟶ Y) :=
  inferInstanceAs (AddCommGroup (Graphs P cs X.word Y.word))

instance homModule (X Y : GraphCategory P cs) : Module k (X ⟶ Y) :=
  inferInstanceAs (Module k (Graphs P cs X.word Y.word))

theorem graph_zero (X Y : GraphCategory P cs) : graph X Y 0 (zero_mem _) = 0 :=
  graph_congr rfl

theorem graph_add {X Y : GraphCategory P cs} (c d : P.LayerAlgebra)
    (hc : c ∈ combinations P X.word Y.word) (hd : d ∈ combinations P X.word Y.word) :
    graph X Y c hc + graph X Y d hd = graph X Y (c + d) (add_mem hc hd) :=
  graph_congr rfl

theorem smul_graph {X Y : GraphCategory P cs} (t : k) (c : P.LayerAlgebra)
    (hc : c ∈ combinations P X.word Y.word) :
    t • graph X Y c hc = graph X Y (t • c) (Submodule.smul_mem _ t hc) :=
  graph_congr rfl

theorem add_comp_eq {X Y Z : GraphCategory P cs} (f f' : X ⟶ Y) (g : Y ⟶ Z) :
    (f + f') ≫ g = f ≫ g + f' ≫ g := by
  obtain ⟨a, ha, rfl⟩ := exists_graph f
  obtain ⟨b, hb, rfl⟩ := exists_graph f'
  obtain ⟨c, hc, rfl⟩ := exists_graph g
  simp only [graph_add, graph_comp, add_mul]

theorem comp_add_eq {X Y Z : GraphCategory P cs} (f : X ⟶ Y) (g g' : Y ⟶ Z) :
    f ≫ (g + g') = f ≫ g + f ≫ g' := by
  obtain ⟨a, ha, rfl⟩ := exists_graph f
  obtain ⟨b, hb, rfl⟩ := exists_graph g
  obtain ⟨c, hc, rfl⟩ := exists_graph g'
  simp only [graph_add, graph_comp, mul_add]

instance preadditive : Preadditive (GraphCategory P cs) where
  homGroup := homAddCommGroup
  add_comp _ _ _ f f' g := add_comp_eq f f' g
  comp_add _ _ _ f g g' := comp_add_eq f g g'

theorem smul_comp_eq {X Y Z : GraphCategory P cs} (t : k) (f : X ⟶ Y) (g : Y ⟶ Z) :
    (t • f) ≫ g = t • (f ≫ g) := by
  obtain ⟨a, ha, rfl⟩ := exists_graph f
  obtain ⟨b, hb, rfl⟩ := exists_graph g
  simp only [smul_graph, graph_comp, smul_mul_assoc]

theorem comp_smul_eq {X Y Z : GraphCategory P cs} (f : X ⟶ Y) (t : k) (g : Y ⟶ Z) :
    f ≫ (t • g) = t • (f ≫ g) := by
  obtain ⟨a, ha, rfl⟩ := exists_graph f
  obtain ⟨b, hb, rfl⟩ := exists_graph g
  simp only [smul_graph, graph_comp, mul_smul_comm]

instance linear : Linear k (GraphCategory P cs) where
  homModule := homModule
  smul_comp _ _ _ t f g := smul_comp_eq t f g
  comp_smul _ _ _ f t g := comp_smul_eq f t g

/-! ### The monoidal structure -/

instance monoidalCategoryStruct : MonoidalCategoryStruct (GraphCategory P cs) where
  tensorObj X Y := ⟨X.word ++ Y.word⟩
  tensorUnit := ⟨[]⟩
  whiskerLeft X _ _ f := strandsLeft X.word f
  whiskerRight f Z := strandsRight Z.word f
  associator X Y Z := eqToIso (congrArg mk (List.append_assoc X.word Y.word Z.word))
  leftUnitor X := eqToIso (congrArg mk (List.nil_append X.word))
  rightUnitor X := eqToIso (congrArg mk (List.append_nil X.word))

theorem tensor_word (X Y : GraphCategory P cs) : (X ⊗ Y).word = X.word ++ Y.word := rfl

theorem unit_word : (𝟙_ (GraphCategory P cs)).word = [] := rfl

theorem whiskerLeft_mem (X : GraphCategory P cs) {Y Z : GraphCategory P cs} {c : P.LayerAlgebra}
    (hc : c ∈ combinations P Y.word Z.word) :
    whisker X.word [] c ∈ combinations P (X ⊗ Y).word (X ⊗ Z).word := by
  simpa [tensor_word] using whisker_mem_combinations X.word [] hc

theorem whiskerRight_mem {Y Z : GraphCategory P cs} (X : GraphCategory P cs) {c : P.LayerAlgebra}
    (hc : c ∈ combinations P Y.word Z.word) :
    whisker [] X.word c ∈ combinations P (Y ⊗ X).word (Z ⊗ X).word :=
  whisker_mem_combinations [] X.word hc

theorem whiskerLeft_graph (X : GraphCategory P cs) {Y Z : GraphCategory P cs}
    (c : P.LayerAlgebra) (hc : c ∈ combinations P Y.word Z.word) :
    X ◁ graph Y Z c hc = graph (X ⊗ Y) (X ⊗ Z) (whisker X.word [] c) (whiskerLeft_mem X hc) :=
  graph_congr (X := X ⊗ Y) (Y := X ⊗ Z) rfl

theorem graph_whiskerRight {Y Z : GraphCategory P cs} (X : GraphCategory P cs)
    (c : P.LayerAlgebra) (hc : c ∈ combinations P Y.word Z.word) :
    graph Y Z c hc ▷ X = graph (Y ⊗ X) (Z ⊗ X) (whisker [] X.word c) (whiskerRight_mem X hc) :=
  graph_congr (X := Y ⊗ X) (Y := Z ⊗ X) rfl

theorem associator_hom (X Y Z : GraphCategory P cs) : (α_ X Y Z).hom =
    graph ((X ⊗ Y) ⊗ Z) (X ⊗ Y ⊗ Z) 1 (by
      simpa [tensor_word] using one_mem_combinations (P := P) (X.word ++ (Y.word ++ Z.word))) :=
  eqToHom_eq (congrArg mk (List.append_assoc X.word Y.word Z.word))

theorem leftUnitor_hom (X : GraphCategory P cs) :
    (λ_ X).hom = graph (𝟙_ (GraphCategory P cs) ⊗ X) X 1
      (show (1 : P.LayerAlgebra) ∈ combinations P ([] ++ X.word) X.word from
        one_mem_combinations X.word) :=
  eqToHom_eq (X := 𝟙_ (GraphCategory P cs) ⊗ X) (Y := X) (congrArg mk (List.nil_append X.word))

theorem rightUnitor_hom (X : GraphCategory P cs) :
    (ρ_ X).hom = graph (X ⊗ 𝟙_ (GraphCategory P cs)) X 1 (by
      simpa [tensor_word, unit_word] using one_mem_combinations (P := P) X.word) :=
  eqToHom_eq (X := X ⊗ 𝟙_ (GraphCategory P cs)) (Y := X) (congrArg mk (List.append_nil X.word))

theorem tensorHom_eq {X₁ Y₁ X₂ Y₂ : GraphCategory P cs} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    f ⊗ₘ g = f ▷ X₂ ≫ Y₁ ◁ g :=
  rfl

/-- The interchange law: tensor products of composites are composites of tensor products. -/
theorem tensorHom_comp_eq {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : GraphCategory P cs}
    (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (g₁ : Y₁ ⟶ Z₁) (g₂ : Y₂ ⟶ Z₂) :
    (f₁ ⊗ₘ f₂) ≫ (g₁ ⊗ₘ g₂) = (f₁ ≫ g₁) ⊗ₘ (f₂ ≫ g₂) := by
  obtain ⟨a, ha, rfl⟩ := exists_graph f₁
  obtain ⟨b, hb, rfl⟩ := exists_graph f₂
  obtain ⟨c, hc, rfl⟩ := exists_graph g₁
  obtain ⟨d, hd, rfl⟩ := exists_graph g₂
  simp only [tensorHom_eq, graph_whiskerRight, whiskerLeft_graph, graph_comp]
  rw [graph_eq_graph_iff]
  have key := mul_mem_consequences_left (whiskerRight_mem X₂ ha)
    (mul_mem_consequences_right (interchange_mem_consequences (cs := cs) hc hb)
      (whiskerLeft_mem Z₁ hd))
  have e : whisker [] X₂.word a * whisker Y₁.word [] b *
        (whisker [] Y₂.word c * whisker Z₁.word [] d) -
      whisker [] X₂.word (a * c) * whisker Z₁.word [] (b * d) =
      -(whisker [] X₂.word a * ((whisker [] X₂.word c * whisker Z₁.word [] b -
        whisker Y₁.word [] b * whisker [] Y₂.word c) * whisker Z₁.word [] d)) := by
    simp only [map_mul, mul_sub, sub_mul, neg_sub, mul_assoc]
  rw [e]
  exact neg_mem key

theorem id_tensorHom_id_eq (X Y : GraphCategory P cs) : 𝟙 X ⊗ₘ 𝟙 Y = 𝟙 (X ⊗ Y) := by
  simp only [tensorHom_eq, id_eq, graph_whiskerRight, whiskerLeft_graph, graph_comp]
  exact graph_congr (by rw [map_one, map_one, mul_one])

theorem whiskerLeft_id_eq (X Y : GraphCategory P cs) : X ◁ 𝟙 Y = 𝟙 (X ⊗ Y) := by
  simp only [id_eq, whiskerLeft_graph]
  exact graph_congr (map_one _)

theorem id_whiskerRight_eq (X Y : GraphCategory P cs) : 𝟙 X ▷ Y = 𝟙 (X ⊗ Y) := by
  simp only [id_eq, graph_whiskerRight]
  exact graph_congr (map_one _)

theorem associator_naturality_eq {X₁ X₂ X₃ Y₁ Y₂ Y₃ : GraphCategory P cs} (f₁ : X₁ ⟶ Y₁)
    (f₂ : X₂ ⟶ Y₂) (f₃ : X₃ ⟶ Y₃) :
    ((f₁ ⊗ₘ f₂) ⊗ₘ f₃) ≫ (α_ Y₁ Y₂ Y₃).hom = (α_ X₁ X₂ X₃).hom ≫ (f₁ ⊗ₘ (f₂ ⊗ₘ f₃)) := by
  obtain ⟨a, ha, rfl⟩ := exists_graph f₁
  obtain ⟨b, hb, rfl⟩ := exists_graph f₂
  obtain ⟨c, hc, rfl⟩ := exists_graph f₃
  simp only [tensorHom_eq, graph_whiskerRight, whiskerLeft_graph, graph_comp, associator_hom]
  refine graph_congr ?_
  rw [mul_one, one_mul, map_mul, map_mul, mul_assoc]
  simp only [whisker_whisker, List.append_nil, List.nil_append, tensor_word]

theorem leftUnitor_naturality_eq {X Y : GraphCategory P cs} (f : X ⟶ Y) :
    𝟙_ (GraphCategory P cs) ◁ f ≫ (λ_ Y).hom = (λ_ X).hom ≫ f := by
  obtain ⟨a, ha, rfl⟩ := exists_graph f
  simp only [whiskerLeft_graph, leftUnitor_hom, graph_comp]
  exact graph_congr (by rw [mul_one, one_mul, unit_word, whisker_nil_nil])

theorem rightUnitor_naturality_eq {X Y : GraphCategory P cs} (f : X ⟶ Y) :
    f ▷ 𝟙_ (GraphCategory P cs) ≫ (ρ_ Y).hom = (ρ_ X).hom ≫ f := by
  obtain ⟨a, ha, rfl⟩ := exists_graph f
  simp only [graph_whiskerRight, rightUnitor_hom, graph_comp]
  exact graph_congr (by rw [mul_one, one_mul, unit_word, whisker_nil_nil])

theorem pentagon_eq (X₁ X₂ X₃ X₄ : GraphCategory P cs) :
    (α_ X₁ X₂ X₃).hom ▷ X₄ ≫ (α_ X₁ (X₂ ⊗ X₃) X₄).hom ≫ X₁ ◁ (α_ X₂ X₃ X₄).hom =
      (α_ (X₁ ⊗ X₂) X₃ X₄).hom ≫ (α_ X₁ X₂ (X₃ ⊗ X₄)).hom := by
  simp only [associator_hom, graph_whiskerRight, whiskerLeft_graph, graph_comp]
  exact graph_congr (by simp only [map_one, mul_one])

theorem triangle_eq (X Y : GraphCategory P cs) :
    (α_ X (𝟙_ _) Y).hom ≫ X ◁ (λ_ Y).hom = (ρ_ X).hom ▷ Y := by
  simp only [associator_hom, leftUnitor_hom, rightUnitor_hom, graph_whiskerRight,
    whiskerLeft_graph, graph_comp]
  exact graph_congr (by simp only [map_one, mul_one])

/-- The strict monoidal structure: the tensor product juxtaposes colour sequences and graphs, and
the associator and the unitors are identities of objects.
See more: Elias–Williamson, *Soergel calculus*, Definition 5.2. -/
instance monoidalCategory : MonoidalCategory (GraphCategory P cs) where
  tensorHom_def f g := tensorHom_eq f g
  id_tensorHom_id := id_tensorHom_id_eq
  tensorHom_comp_tensorHom := tensorHom_comp_eq
  whiskerLeft_id := whiskerLeft_id_eq
  id_whiskerRight := id_whiskerRight_eq
  associator_naturality := associator_naturality_eq
  leftUnitor_naturality := leftUnitor_naturality_eq
  rightUnitor_naturality := rightUnitor_naturality_eq
  pentagon := pentagon_eq
  triangle := triangle_eq

instance monoidalPreadditive : MonoidalPreadditive (GraphCategory P cs) where
  whiskerLeft_zero {X Y Z} := by
    rw [← graph_zero, whiskerLeft_graph, ← graph_zero]
    exact graph_congr (map_zero _)
  zero_whiskerRight {X Y Z} := by
    rw [← graph_zero, graph_whiskerRight, ← graph_zero]
    exact graph_congr (map_zero _)
  whiskerLeft_add f g := by
    obtain ⟨a, ha, rfl⟩ := exists_graph f
    obtain ⟨b, hb, rfl⟩ := exists_graph g
    simp only [graph_add, whiskerLeft_graph, map_add]
  add_whiskerRight f g := by
    obtain ⟨a, ha, rfl⟩ := exists_graph f
    obtain ⟨b, hb, rfl⟩ := exists_graph g
    simp only [graph_add, graph_whiskerRight, map_add]

instance monoidalLinear : MonoidalLinear k (GraphCategory P cs) where
  whiskerLeft_smul X _ _ t f := by
    obtain ⟨a, ha, rfl⟩ := exists_graph f
    simp only [smul_graph, whiskerLeft_graph, map_smul]
  smul_whiskerRight t {_ _} f X := by
    obtain ⟨a, ha, rfl⟩ := exists_graph f
    simp only [smul_graph, graph_whiskerRight, map_smul]

end GraphCategory

end ComplementaryLemmas
