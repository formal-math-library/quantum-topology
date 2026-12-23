import Canon.RepresentationTheory.Soergel.Diagrammatic.BottSamelsonCategory.Relations

/-!
# Stacking and juxtaposition of graphs modulo the relations

Stacking and placing strands at the sides of a graph descend to the quotients by the relations;
two graphs side by side may be slid past each other.
-/

noncomputable section

open Module

namespace CoxeterMatrix.Realization

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [IsDomain k]
  [AddCommGroup h] [Module k h] [Module.Free k h] [Module.Finite k h] {P : M.Realization k h}
  {W : Type*} [Group W] {cs : CoxeterSystem M W}

namespace GraphSpace

variable {x x' y y' z : List B} {m n p : ℤ}

variable (cs) in
/-- The class of a combination of graphs. -/
def mk (c : P.LayerAlgebra) (hc : c ∈ P.graphCombinations x y n) : P.GraphSpace cs x y n :=
  Submodule.Quotient.mk ⟨c, hc⟩

theorem mk_eq_mk_iff {c d : P.LayerAlgebra} {hc : c ∈ P.graphCombinations x y n}
    {hd : d ∈ P.graphCombinations x y n} :
    mk cs c hc = mk cs d hd ↔ c - d ∈ P.relationCombinations cs x y n := by
  rw [mk, mk, Submodule.Quotient.eq]
  rfl

theorem exists_mk (f : P.GraphSpace cs x y n) :
    ∃ (c : P.LayerAlgebra) (hc : c ∈ P.graphCombinations x y n), mk cs c hc = f := by
  obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ f
  exact ⟨c, hc, rfl⟩

theorem mk_congr {c d : P.LayerAlgebra} {hc : c ∈ P.graphCombinations x y n}
    {hd : d ∈ P.graphCombinations x y n} (h : c = d) : mk cs c hc = mk cs d hd := by
  subst h; rfl

/-- Stacking two combinations of graphs and taking the class. -/
def compAux (hp : m + n = p) :
    P.graphCombinations y z n →ₗ[k] P.graphCombinations x y m →ₗ[k] P.GraphSpace cs x z p :=
  LinearMap.mk₂ k (fun d c => mk cs (c.1 * d.1) (mul_mem_graphCombinations c.2 d.2 hp))
    (fun a b c => congrArg Submodule.Quotient.mk (Subtype.ext (mul_add c.1 a.1 b.1)))
    (fun t a c => congrArg Submodule.Quotient.mk (Subtype.ext (mul_smul_comm t c.1 a.1)))
    (fun d a b => congrArg Submodule.Quotient.mk (Subtype.ext (add_mul a.1 b.1 d.1)))
    (fun t d a => congrArg Submodule.Quotient.mk (Subtype.ext (smul_mul_assoc t a.1 d.1)))

/-- Stacking, the second argument on top. -/
def comp (hp : m + n = p) :
    P.GraphSpace cs x y m →ₗ[k] P.GraphSpace cs y z n →ₗ[k] P.GraphSpace cs x z p :=
  Submodule.liftQ _
    (Submodule.liftQ _ (compAux hp) fun _ hd => LinearMap.ext fun c =>
      (Submodule.Quotient.mk_eq_zero _).2 (mul_mem_relationCombinations_left c.2 hd hp)).flip
    fun _ hc => Submodule.linearMap_qext _ <| LinearMap.ext fun d =>
      (Submodule.Quotient.mk_eq_zero _).2 (mul_mem_relationCombinations_right hc d.2 hp)

theorem comp_mk (hp : m + n = p) (c d : P.LayerAlgebra) (hc : c ∈ P.graphCombinations x y m)
    (hd : d ∈ P.graphCombinations y z n) :
    comp hp (mk cs c hc) (mk cs d hd) = mk cs (c * d) (mul_mem_graphCombinations hc hd hp) :=
  rfl

/-- Placing the strands `l` on the left. -/
def whiskerLeft (l : List B) : P.GraphSpace cs x y n →ₗ[k] P.GraphSpace cs (l ++ x) (l ++ y) n :=
  Submodule.mapQ _ _
    ((Realization.whisker l []).toLinearMap.restrict fun _ hc => by
      simpa using whisker_mem_graphCombinations l [] hc)
    fun _ hc => by simpa using whisker_mem_relationCombinations l [] hc

theorem whiskerLeft_mk (l : List B) (c : P.LayerAlgebra) (hc : c ∈ P.graphCombinations x y n) :
    whiskerLeft l (mk cs c hc) = mk cs (Realization.whisker l [] c)
      (by simpa using whisker_mem_graphCombinations l [] hc) :=
  rfl

/-- Placing the strands `r` on the right. -/
def whiskerRight (r : List B) : P.GraphSpace cs x y n →ₗ[k] P.GraphSpace cs (x ++ r) (y ++ r) n :=
  Submodule.mapQ _ _
    ((Realization.whisker [] r).toLinearMap.restrict fun _ hc =>
      whisker_mem_graphCombinations [] r hc)
    fun _ hc => whisker_mem_relationCombinations [] r hc

theorem whiskerRight_mk (r : List B) (c : P.LayerAlgebra) (hc : c ∈ P.graphCombinations x y n) :
    whiskerRight r (mk cs c hc) = mk cs (Realization.whisker [] r c)
      (whisker_mem_graphCombinations [] r hc) :=
  rfl

omit [IsDomain k] in
theorem boxWord_mem {l r : List B} {i : ℤ} (a : SymmetricAlgebra.doubledIntGrading k (Dual k h) i)
    (hlr : l ++ r = y) :
    word [(⟨l, .box i a, r⟩ : P.Layer)] ∈ P.graphCombinations y y i := by
  subst hlr
  exact word_mem (IsGraph.single (⟨l, .box i a, r⟩ : P.Layer))

/-- Placing a box of degree `i` between the strands `l` and `r` on top. -/
def addBox {l r : List B} (hlr : l ++ r = y) {i : ℤ} (hp : m + i = p) :
    SymmetricAlgebra.doubledIntGrading k (Dual k h) i →ₗ[k]
      P.GraphSpace cs x y m →ₗ[k] P.GraphSpace cs x y p :=
  LinearMap.flip <| LinearMap.mk₂ k
    (fun f a => comp hp f (mk cs (word [⟨l, .box i a, r⟩]) (boxWord_mem a hlr)))
    (fun f g _ => LinearMap.map_add₂ _ f g _)
    (fun t f _ => LinearMap.map_smul₂ _ t f _)
    (fun f a b => by
      refine (congrArg (comp hp f) ?_).trans (map_add (comp hp f) _ _)
      refine mk_eq_mk_iff.2 ?_
      have hr := whisker_mem_relationCombinations l r
        (relation_mem_relationCombinations (cs := cs) (IsDefiningRelation.boxAdd (P := P) i a b))
      simpa [whisker_word, Layer.whisker, hlr, sub_sub] using hr)
    (fun t f a => by
      refine (congrArg (comp hp f) ?_).trans (map_smul (comp hp f) t _)
      refine mk_eq_mk_iff.2 ?_
      have hr := whisker_mem_relationCombinations l r
        (relation_mem_relationCombinations (cs := cs) (IsDefiningRelation.boxSMul (P := P) i t a))
      simpa [whisker_word, Layer.whisker, hlr] using hr)

theorem addBox_mk {l r : List B} (hlr : l ++ r = y) {i : ℤ} (hp : m + i = p)
    (a : SymmetricAlgebra.doubledIntGrading k (Dual k h) i) (c : P.LayerAlgebra)
    (hc : c ∈ P.graphCombinations x y m) :
    addBox hlr hp a (mk cs c hc) = mk cs (c * word [⟨l, .box i a, r⟩])
      (mul_mem_graphCombinations hc (boxWord_mem a hlr) hp) :=
  rfl

end GraphSpace

variable {x x' y y' z : List B} {m n p : ℤ}

theorem layer_interchange (a b : P.Layer) (hp : a.gen.degree + b.gen.degree = p) :
    word [a.whisker [] b.bottom, b.whisker a.top []] -
        word [b.whisker a.bottom [], a.whisker [] b.top] ∈
      P.relationCombinations cs (a.bottom ++ b.bottom) (a.top ++ b.top) p := by
  obtain ⟨la, g, ra⟩ := a
  obtain ⟨lb, g', rb⟩ := b
  have h := whisker_mem_relationCombinations la rb
    (relation_mem_relationCombinations (cs := cs)
      (IsDefiningRelation.interchange g g' (ra ++ lb)))
  subst hp
  simpa [Layer.whisker, Layer.bottom, Layer.top, whisker_word, map_sub] using h

theorem graph_layer_interchange {ls : List P.Layer} (hls : IsGraph ls x x' m) (b : P.Layer)
    (hp : m + b.gen.degree = p) :
    word (ls.map (Layer.whisker [] b.bottom)) * word [b.whisker x' []] -
        word [b.whisker x []] * word (ls.map (Layer.whisker [] b.top)) ∈
      P.relationCombinations cs (x ++ b.bottom) (x' ++ b.top) p := by
  induction hls using IsGraph.induction generalizing p with
  | nil x => simp [word_nil]
  | @cons a ls x' m hls ih =>
    rename_i hls
    set r := word [a.whisker [] b.bottom]
    set r' := word [a.whisker [] b.top]
    have hr : r ∈ P.graphCombinations (a.bottom ++ b.bottom) (a.top ++ b.bottom) a.gen.degree := by
      simpa [r] using word_mem ((IsGraph.single a).whisker [] b.bottom)
    have hls' : word (ls.map (Layer.whisker [] b.top)) ∈
        P.graphCombinations (a.top ++ b.top) (x' ++ b.top) m := by
      simpa using word_mem (hls.whisker [] b.top)
    have h₁ := mul_mem_relationCombinations_left (cs := cs) hr (ih (p := m + b.gen.degree) rfl)
      (p := p) (by omega)
    have h₂ := mul_mem_relationCombinations_right (cs := cs) (layer_interchange a b rfl) hls'
      (p := p) (by omega)
    have key : word ((a :: ls).map (Layer.whisker [] b.bottom)) * word [b.whisker x' []] -
        word [b.whisker a.bottom []] * word ((a :: ls).map (Layer.whisker [] b.top)) =
      r * (word (ls.map (Layer.whisker [] b.bottom)) * word [b.whisker x' []] -
          word [b.whisker a.top []] * word (ls.map (Layer.whisker [] b.top))) +
        (word [a.whisker [] b.bottom, b.whisker a.top []] -
          word [b.whisker a.bottom [], a.whisker [] b.top]) *
            word (ls.map (Layer.whisker [] b.top)) := by
      simp only [r, mul_sub, sub_mul, ← word_append, List.map_cons, List.cons_append,
        List.nil_append]
      abel
    rw [key]
    exact add_mem h₁ h₂

theorem graph_graph_interchange {ls ls' : List P.Layer} (hls : IsGraph ls x x' m)
    (hls' : IsGraph ls' y y' n) (hp : m + n = p) :
    word (ls.map (Layer.whisker [] y)) * word (ls'.map (Layer.whisker x' [])) -
        word (ls'.map (Layer.whisker x [])) * word (ls.map (Layer.whisker [] y')) ∈
      P.relationCombinations cs (x ++ y) (x' ++ y') p := by
  induction hls' using IsGraph.induction generalizing p with
  | nil y => simp [word_nil]
  | @cons b ls' y' n hls' ih =>
    rename_i hls'
    have hb : word [b.whisker x []] ∈
        P.graphCombinations (x ++ b.bottom) (x ++ b.top) b.gen.degree := by
      simpa using word_mem ((IsGraph.single b).whisker x [])
    have hc : word (ls'.map (Layer.whisker x' [])) ∈
        P.graphCombinations (x' ++ b.top) (x' ++ y') n := by
      simpa using word_mem (hls'.whisker x' [])
    have h₁ := mul_mem_relationCombinations_right (cs := cs)
      (graph_layer_interchange hls b rfl) hc (p := p) (by omega)
    have h₂ := mul_mem_relationCombinations_left (cs := cs) hb (ih (p := m + n) rfl)
      (p := p) (by omega)
    have key : word (ls.map (Layer.whisker [] b.bottom)) *
          word ((b :: ls').map (Layer.whisker x' [])) -
        word ((b :: ls').map (Layer.whisker x [])) * word (ls.map (Layer.whisker [] y')) =
      (word (ls.map (Layer.whisker [] b.bottom)) * word [b.whisker x' []] -
          word [b.whisker x []] * word (ls.map (Layer.whisker [] b.top))) *
            word (ls'.map (Layer.whisker x' [])) +
        word [b.whisker x []] * (word (ls.map (Layer.whisker [] b.top)) *
            word (ls'.map (Layer.whisker x' [])) -
          word (ls'.map (Layer.whisker x [])) * word (ls.map (Layer.whisker [] y'))) := by
      simp only [mul_sub, sub_mul, ← word_append, List.map_cons, List.cons_append,
        List.nil_append, List.append_assoc]
      abel
    rw [key]
    exact add_mem h₁ h₂

/-- Two combinations of graphs side by side may be slid past each other. -/
theorem interchange_mem_relationCombinations {c d : P.LayerAlgebra}
    (hc : c ∈ P.graphCombinations x x' m) (hd : d ∈ P.graphCombinations y y' n) (hp : m + n = p) :
    whisker [] y c * whisker x' [] d - whisker x [] d * whisker [] y' c ∈
      P.relationCombinations cs (x ++ y) (x' ++ y') p := by
  induction hc using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb =>
    simp only [map_add, add_mul, mul_add]
    rw [add_sub_add_comm]
    exact add_mem ha hb
  | smul t a _ ha =>
    simp only [map_smul, smul_mul_assoc, mul_smul_comm, ← smul_sub]
    exact Submodule.smul_mem _ t ha
  | mem a ha =>
    obtain ⟨ls, hls, rfl⟩ := ha
    induction hd using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb =>
      simp only [map_add, add_mul, mul_add]
      rw [add_sub_add_comm]
      exact add_mem ha hb
    | smul t a _ ha =>
      simp only [map_smul, smul_mul_assoc, mul_smul_comm, ← smul_sub]
      exact Submodule.smul_mem _ t ha
    | mem b hb =>
      obtain ⟨ls', hls', rfl⟩ := hb
      simp only [whisker_word]
      exact graph_graph_interchange hls hls' hp

end CoxeterMatrix.Realization
