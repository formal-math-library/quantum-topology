/-
Tests for the diagrams of upward strands.
-/
import Canon.KacMoody.Bubble.Sanity
import Canon.Published3.KacMoody.Upward.Sanity
import Canon.Published3.KacMoody.UpwardDiagrams
import Mathlib.LinearAlgebra.FreeAlgebra

namespace Published3

open CategoryTheory _root_.KacMoody PresentedBicategory

universe u v w

variable {I : Type u} {X : Type v} [AddCommGroup X] (k : Type w) [CommRing k] (α : I → X)
  (h : I → X →+ ℤ) (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ)
  [Fact (IsBubbleCompatible α h Q c)]

/-- The identity of `E_x 1_λ` is a diagram of upward strands. -/
theorem id_mem_upwardHoms (x : List I) (lam mu : X)
    (hx : lam + QuantumGroup.Udot.wtDiv α (x.map fun i => (1, i, 1)) = mu) :
    𝟙 _ ∈ upwardHoms k α h Q c x x lam mu hx hx :=
  Submodule.subset_span ⟨1, one_mem _, one_mem_cells _ _, rfl⟩

/-- The dot on `E_i 1_λ` is a diagram of upward strands. -/
theorem dot_mem_upwardHoms (i : I) (lam : X)
    (hx : lam + QuantumGroup.Udot.wtDiv α ([i].map fun i => (1, i, 1)) = lam + α i) :
    U.dot k α h Q c i lam ∈ upwardHoms k α h Q c [i] [i] lam (lam + α i) hx hx := by
  rw [U.dot_eq_cell]
  exact Submodule.subset_span ⟨_, Submonoid.subset_closure (Or.inl ⟨[], i, [], rfl⟩), _, rfl⟩

/-- The crossing of `E_i` and `E_j` is a diagram of upward strands. -/
theorem cross_mem_upwardHoms (i j : I) (lam : X)
    (hx : lam + QuantumGroup.Udot.wtDiv α ([i, j].map fun i => (1, i, 1)) = lam + α j + α i)
    (hy : lam + QuantumGroup.Udot.wtDiv α ([j, i].map fun i => (1, i, 1)) = lam + α j + α i)
    (he : (U.E k α h Q c i lam (lam + α i) rfl ≫ U.E k α h Q c j (lam + α i) _ rfl) ≫
        eqToHom (congrArg (U.obj k α h Q c) (add_right_comm lam (α i) (α j))) =
      U.word k α h Q c ([j, i].map fun i => (1, i, 1)) lam (lam + α j + α i) hy) :
    U.cross k α h Q c i j lam ≫ eqToHom he ∈
      upwardHoms k α h Q c [i, j] [j, i] lam (lam + α j + α i) hx hy :=
  Submodule.subset_span ⟨gen k α lam [] (Gen.cross i j) [] * 1,
    mul_mem (Submonoid.subset_closure (Or.inr ⟨[], i, j, [], rfl⟩)) (one_mem _), _,
    congrArg₂ (· ≫ ·) (U.cross_eq_cell k α h Q c i j lam) (eqToHom_eq_cell he)⟩

/-- Diagrams of upward strands can be placed on top of each other. -/
theorem comp_mem_upwardHoms {x y z : List I} {lam mu : X}
    {hx : lam + QuantumGroup.Udot.wtDiv α (x.map fun i => (1, i, 1)) = mu}
    {hy : lam + QuantumGroup.Udot.wtDiv α (y.map fun i => (1, i, 1)) = mu}
    {hz : lam + QuantumGroup.Udot.wtDiv α (z.map fun i => (1, i, 1)) = mu}
    {η : U.word k α h Q c _ lam mu hx ⟶ U.word k α h Q c _ lam mu hy}
    {θ : U.word k α h Q c _ lam mu hy ⟶ U.word k α h Q c _ lam mu hz}
    (hη : η ∈ upwardHoms k α h Q c x y lam mu hx hy)
    (hθ : θ ∈ upwardHoms k α h Q c y z lam mu hy hz) :
    η ≫ θ ∈ upwardHoms k α h Q c x z lam mu hx hz := by
  refine (Submodule.span_le (p := (upwardHoms k α h Q c x z lam mu hx hz).comap
    (Linear.rightComp k _ θ))).2 ?_ hη
  rintro η' ⟨d, hd, hd', e1⟩
  refine (Submodule.span_le (p := (upwardHoms k α h Q c x z lam mu hx hz).comap
    (Linear.leftComp k _ η'))).2 ?_ hθ
  rintro θ' ⟨e, he, he', e2⟩
  exact Submodule.subset_span ⟨d * e, mul_mem hd he, mul_mem_cells hd' he',
    congrArg₂ (· ≫ ·) e1 e2⟩

variable {k α}

/-- A product of dots and crossings that leads from the word `x` to the word `y` is a list of layers
that form a diagram from `x` to `y`. -/
theorem exists_isDiag [Nontrivial k] {lam : X} {x y : List (Letter I)}
    {d : PreCell k (Letter I) (Gen I X (LeftGen I X))}
    (hd : d ∈ Submonoid.closure ({d | ∃ u i v, d = gen k α lam u (Gen.dot i) v} ∪
      {d | ∃ u i j v, d = gen k α lam u (Gen.cross i j) v}))
    (hd' : d ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam x y) :
    ∃ l, IsDiag (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam x y l ∧
      d = (l.map (FreeAlgebra.ι k)).prod ∧
      ∀ t ∈ l, (∃ i mu, t.2.1 = Gen.dot i mu) ∨ ∃ i j mu, t.2.1 = Gen.cross i j mu := by
  obtain ⟨l, hl, rfl⟩ : ∃ l : List (Layer (Letter I) (Gen I X (LeftGen I X))),
      (∀ t ∈ l, (∃ i mu, t.2.1 = Gen.dot i mu) ∨ ∃ i j mu, t.2.1 = Gen.cross i j mu) ∧
        (l.map (FreeAlgebra.ι k)).prod = d := by
    clear hd'
    induction hd using Submonoid.closure_induction with
    | mem d hd =>
      rcases hd with ⟨u, i, v, rfl⟩ | ⟨u, i, j, v, rfl⟩
      · exact ⟨[(u, Gen.dot i (wordAct (act α) v lam), v)], by simp, by simp [gen]⟩
      · exact ⟨[(u, Gen.cross i j (wordAct (act α) v lam), v)],
          by simp, by simp [gen]⟩
    | one => exact ⟨[], by simp, rfl⟩
    | mul d e _ _ hd he =>
      obtain ⟨l, hl, rfl⟩ := hd
      obtain ⟨m, hm, rfl⟩ := he
      exact ⟨l ++ m, fun t ht => (List.mem_append.1 ht).elim (hl t) (hm t), by simp⟩
  refine ⟨l, ?_, rfl, hl⟩
  have key : ∀ l : List (Layer (Letter I) (Gen I X (LeftGen I X))),
      FreeAlgebra.basisFreeMonoid k _ (FreeMonoid.ofList l) = (l.map (FreeAlgebra.ι k)).prod := by
    intro l
    simp [FreeAlgebra.basisFreeMonoid, FreeAlgebra.equivMonoidAlgebraFreeMonoid]
  by_contra hl'
  refine (FreeAlgebra.basisFreeMonoid k _).linearIndependent.notMem_span_image
    (s := FreeMonoid.ofList '' {l | IsDiag (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) lam x y l}) (x := FreeMonoid.ofList l) (by simpa using hl') ?_
  rw [key]
  refine Submodule.span_mono ?_ hd'
  rintro _ ⟨m, hm, rfl⟩
  exact ⟨FreeMonoid.ofList m, ⟨m, hm, rfl⟩, key m⟩

/-- A diagram of upward strands only changes the order of the strands. -/
theorem perm_of_isDiag {lam : X} {x y : List (Letter I)}
    {l : List (Layer (Letter I) (Gen I X (LeftGen I X)))}
    (hl : IsDiag (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam x y l)
    (hl' : ∀ t ∈ l, (∃ i mu, t.2.1 = Gen.dot i mu) ∨ ∃ i j mu, t.2.1 = Gen.cross i j mu) :
    x.Perm y := by
  induction l generalizing x with
  | nil => exact hl ▸ List.Perm.refl _
  | cons t l ih =>
    obtain ⟨-, -, rfl, h1⟩ := hl
    refine List.Perm.trans ?_ (ih h1 fun s hs => hl' s (List.mem_cons_of_mem _ hs))
    refine List.Perm.append_right _ (List.Perm.append_left _ ?_)
    rcases hl' t List.mem_cons_self with ⟨i, mu, h2⟩ | ⟨i, j, mu, h2⟩
    · rw [h2]
      exact List.Perm.refl _
    · rw [h2]
      exact List.Perm.swap _ _ _

variable (k α)

/-- The sequence of signs and colours of the 1-morphism `E_x 1_λ`. -/
theorem plainWord_upward (x : List I) :
    plainWord (x.map fun i => ((1 : ℤˣ), i, 1)) = x.map fun i => (1, i) := by
  induction x with
  | nil => rfl
  | cons i x ih => simpa [plainWord] using ih

/-- There are no diagrams of upward strands between sequences that are not rearrangements of each
other. -/
theorem upwardHoms_eq_bot {x y : List I} (hxy : ¬ x.Perm y) (lam mu : X)
    (hx : lam + QuantumGroup.Udot.wtDiv α (x.map fun i => (1, i, 1)) = mu)
    (hy : lam + QuantumGroup.Udot.wtDiv α (y.map fun i => (1, i, 1)) = mu) :
    upwardHoms k α h Q c x y lam mu hx hy = ⊥ := by
  rcases subsingleton_or_nontrivial k with hk | hk
  · exact Subsingleton.elim _ _
  · refine Submodule.span_eq_bot.2 ?_
    rintro _ ⟨d, hd, hd', -⟩
    obtain ⟨l, h1, -, h2⟩ := exists_isDiag hd hd'
    refine absurd ?_ hxy
    have h3 := perm_of_isDiag h1 h2
    change List.Perm (plainWord _) (plainWord _) at h3
    rw [plainWord_upward, plainWord_upward] at h3
    exact (List.map_perm_map_iff fun i j hij => congrArg Prod.snd hij).1 h3

/-- Without strands the only diagrams of upward strands are the multiples of the identity. -/
theorem upwardHoms_nil (lam : X)
    (hx : lam + QuantumGroup.Udot.wtDiv α (([] : List I).map fun i => (1, i, 1)) = lam) :
    upwardHoms k α h Q c [] [] lam lam hx hx = Submodule.span k {𝟙 _} := by
  rcases subsingleton_or_nontrivial k with hk | hk
  · exact Subsingleton.elim _ _
  · refine le_antisymm (Submodule.span_mono ?_) ?_
    · rintro _ ⟨d, hd, hd', rfl⟩
      obtain ⟨l, h1, rfl, h2⟩ := exists_isDiag hd hd'
      cases l with
      | nil => rfl
      | cons t l =>
        exfalso
        have h3 : [] = t.1 ++ Gen.dom leftDom t.2.1 ++ t.2.2 := h1.2.2.1
        rcases h2 t List.mem_cons_self with ⟨i, mu, h4⟩ | ⟨i, j, mu, h4⟩ <;>
          simp [h4, Gen.dom, Gen.dot, Gen.cross] at h3
    · exact (Submodule.span_singleton_le_iff_mem _ _).2 (id_mem_upwardHoms k α h Q c [] lam lam hx)

/-- A diagram of upward strands on a single strand is a power of the dot. -/
theorem exists_eq_dot_pow {i : I} {lam : X} {y : List (Letter I)}
    {l : List (Layer (Letter I) (Gen I X (LeftGen I X)))}
    (hl : IsDiag (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam [(1, i)] y l)
    (hl' : ∀ t ∈ l, (∃ i mu, t.2.1 = Gen.dot i mu) ∨ ∃ i j mu, t.2.1 = Gen.cross i j mu) :
    ∃ n : ℕ, (l.map (FreeAlgebra.ι k)).prod = gen k α lam [] (Gen.dot i) [] ^ n := by
  induction l with
  | nil => exact ⟨0, rfl⟩
  | cons t l ih =>
    obtain ⟨u, g, v⟩ := t
    obtain ⟨h1, -, h2, h3⟩ := hl
    rcases hl' _ List.mem_cons_self with ⟨j, mu, h4⟩ | ⟨j, j', mu, h4⟩
    · dsimp only at h1 h2 h3 h4
      subst h4
      change [(1, i)] = u ++ [(1, j)] ++ v at h2
      obtain ⟨rfl, rfl, rfl⟩ : u = [] ∧ v = [] ∧ i = j := by
        cases u <;> cases v <;> simp_all
      obtain ⟨n, h5⟩ := ih h3 fun s hs => hl' s (List.mem_cons_of_mem _ hs)
      refine ⟨n + 1, ?_⟩
      rw [List.map_cons, List.prod_cons, h5, pow_succ']
      congr 1
      exact congrArg (fun nu => FreeAlgebra.ι k ([], Gen.dot i nu, [])) h1
    · exfalso
      dsimp only at h2 h4
      subst h4
      change [(1, i)] = u ++ [(1, j), (1, j')] ++ v at h2
      have h5 := congrArg List.length h2
      simp only [List.length_append, List.length_cons, List.length_nil] at h5
      omega

/-- On a single strand the diagrams of upward strands are the polynomials in the dot. -/
theorem upwardHoms_singleton (i : I) (lam : X)
    (hx : lam + QuantumGroup.Udot.wtDiv α ([i].map fun i => (1, i, 1)) = lam + α i) :
    upwardHoms k α h Q c [i] [i] lam (lam + α i) hx hx =
      Submodule.span k (Set.range fun n : ℕ => End.asHom (End.of (U.dot k α h Q c i lam) ^ n)) := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rcases subsingleton_or_nontrivial k with hk | hk
    · exact (Subsingleton.elim _ _).le
    · refine Submodule.span_mono ?_
      rintro _ ⟨d, hd, hd', rfl⟩
      obtain ⟨l, h1, rfl, h2⟩ := exists_isDiag hd hd'
      obtain ⟨n, h3⟩ := exists_eq_dot_pow k α h1 h2
      exact ⟨n, (congrArg (fun x => End.asHom (End.of x ^ n)) (U.dot_eq_cell k α h Q c i lam)).trans
        ((cell_pow _ n).trans (cell_congr h3.symm))⟩
  · rintro _ ⟨n, rfl⟩
    induction n with
    | zero => exact id_mem_upwardHoms k α h Q c [i] lam _ hx
    | succ n ih =>
      have h1 := comp_mem_upwardHoms k α h Q c (x := [i]) (y := [i]) (z := [i]) (hx := hx)
        (hy := hx) (hz := hx) (dot_mem_upwardHoms k α h Q c i lam hx) ih
      exact Set.mem_of_eq_of_mem (pow_succ (End.of (U.dot k α h Q c i lam)) n) h1

section Upward

open Published3.KacMoody

open scoped TensorProduct

variable {k α}

/-- A word of upward letters that contains the letter `E_i`. -/
theorem exists_of_upWord_eq {x : List I} {u v : List (Letter I)} {i : I}
    (hx : upWord x = u ++ (1, i) :: v) :
    ∃ u' v', x = u' ++ i :: v' ∧ u = upWord u' ∧ v = upWord v' := by
  obtain ⟨u', x', rfl, rfl, hx'⟩ := List.map_eq_append_iff.1 hx
  obtain ⟨j, v', rfl, hj, rfl⟩ := List.map_eq_cons_iff.1 hx'
  cases hj
  exact ⟨u', v', rfl, rfl, rfl⟩

/-- A diagram of dots and crossings of upward strands comes from a diagram of `B`. -/
theorem exists_halfUp_eq {lam : X} {x y : List I}
    {l : List (Layer (Letter I) (Gen I X (LeftGen I X)))}
    (hl : IsDiag (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam (upWord x)
      (upWord y) l)
    (hl' : ∀ t ∈ l, (∃ i mu, t.2.1 = Gen.dot i mu) ∨ ∃ i j mu, t.2.1 = Gen.cross i j mu) :
    ∃ m ∈ cells k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod ()
      x y, halfUp k α lam m = (l.map (FreeAlgebra.ι k)).prod := by
  induction l generalizing x with
  | nil =>
    obtain rfl : x = y := List.map_injective_iff.2 (fun i j h => congrArg Prod.snd h) hl
    exact ⟨1, one_mem_cells _ _, map_one _⟩
  | cons t l ih =>
    obtain ⟨u, g, v⟩ := t
    obtain ⟨h1, -, h2, h3⟩ := hl
    have hl'' := fun s hs => hl' s (List.mem_cons_of_mem _ hs)
    rcases hl' _ List.mem_cons_self with ⟨i, mu, h4⟩ | ⟨i, j, mu, h4⟩
    · dsimp only at h1 h2 h3 h4
      subst h4
      obtain ⟨u', v', rfl, rfl, rfl⟩ := exists_of_upWord_eq
        (h2.trans (List.append_assoc u [(1, i)] v))
      obtain ⟨m, hm, h5⟩ := ih (x := u' ++ i :: v')
        (by simpa [Gen.cod, Gen.dot] using h3) hl''
      refine ⟨halfDot k u' i v' * m,
        mul_mem_cells (by simpa using halfDot_mem_cells u' i v') hm, ?_⟩
      rw [map_mul, h5, halfUp_halfDot, List.map_cons, List.prod_cons]
      exact congrArg (fun nu => FreeAlgebra.ι k (upWord u', Gen.dot i nu, upWord v') * _) h1.symm
    · dsimp only at h1 h2 h3 h4
      subst h4
      obtain ⟨u', w', rfl, rfl, hw⟩ := exists_of_upWord_eq (v := (1, j) :: v)
        (h2.trans (List.append_assoc u [(1, i), (1, j)] v))
      obtain ⟨_, v', rfl, hj, rfl⟩ := List.map_eq_cons_iff.1 hw.symm
      cases hj
      obtain ⟨m, hm, h5⟩ := ih (x := u' ++ j :: i :: v')
        (by simpa [upWord, Gen.cod, Gen.cross] using h3) hl''
      refine ⟨halfCross k u' i j v' * m,
        mul_mem_cells (by simpa using halfCross_mem_cells u' i j v') hm, ?_⟩
      rw [map_mul, h5, halfUp_halfCross, List.map_cons, List.prod_cons]
      exact congrArg (fun nu => FreeAlgebra.ι k (upWord u', Gen.cross i j nu, upWord v') * _)
        h1.symm

/-- The upward orientations of a diagram of `B` are a product of dots and crossings. -/
theorem halfUp_prod_mem (lam : X) (l : List (Layer I (HalfGen I))) :
    halfUp k α lam (l.map (FreeAlgebra.ι k)).prod ∈ Submonoid.closure
      ({d : PreCell k (Letter I) (Gen I X (LeftGen I X)) |
          ∃ u i v, d = gen k α lam u (Gen.dot i) v} ∪
        {d | ∃ u i j v, d = gen k α lam u (Gen.cross i j) v}) := by
  rw [map_list_prod, List.map_map]
  refine Submonoid.list_prod_mem _ fun d hd => Submonoid.subset_closure ?_
  obtain ⟨⟨u, ⟨i, _ | j⟩, v⟩, -, rfl⟩ := List.mem_map.1 hd
  · exact Or.inl ⟨upWord u, i, upWord v, halfUp_ι k α lam _⟩
  · exact Or.inr ⟨upWord u, i, j, upWord v, halfUp_ι k α lam _⟩

variable {x y : List I} {lam mu : X}
  (hx : lam + QuantumGroup.Udot.wtDiv α (x.map fun i => (1, i, 1)) = mu)
  (hy : lam + QuantumGroup.Udot.wtDiv α (y.map fun i => (1, i, 1)) = mu)

/-- The upward orientations of the diagrams of `B` from `x` to `y` lead from `E_x 1_λ` to
`E_y 1_λ`. -/
theorem halfUp_mem_cells_word {m : PreCell k I (HalfGen I)}
    (hm : m ∈ cells k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom
      HalfGen.cod () x y) :
    halfUp k α lam m ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
      (U.word k α h Q c _ lam mu hx).1 (U.word k α h Q c _ lam mu hy).1 := by
  change _ ∈ cells k _ _ _ _ lam (plainWord _) (plainWord _)
  rw [plainWord_upward, plainWord_upward]
  exact halfUp_mem_cells lam hm

/-- The diagrams of upward strands are the upward orientations of the diagrams of `B`. -/
theorem mem_upwardHoms_iff_exists_halfUp
    (η : U.word k α h Q c (x.map fun i => (1, i, 1)) lam mu hx ⟶
      U.word k α h Q c (y.map fun i => (1, i, 1)) lam mu hy) :
    η ∈ upwardHoms k α h Q c x y lam mu hx hy ↔
      ∃ (m : PreCell k I (HalfGen I)) (hm : m ∈ cells k (fun (_ : I) (a : Unit) => a)
        (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod () x y),
        η = Hom₂.mk _ (halfUp k α lam m) (halfUp_mem_cells_word h Q c hx hy hm) := by
  constructor
  · intro hη
    rcases subsingleton_or_nontrivial k with hk | hk
    · exact ⟨0, zero_mem _, (Module.subsingleton k (U.word k α h Q c _ lam mu hx ⟶
        U.word k α h Q c _ lam mu hy)).elim _ _⟩
    induction hη using Submodule.span_induction with
    | mem η hη =>
      obtain ⟨d, hd, hd', rfl⟩ := hη
      obtain ⟨l, hl, rfl, hl'⟩ := exists_isDiag hd hd'
      have hl2 : IsDiag (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
          (plainWord _) (plainWord _) l := hl
      rw [plainWord_upward, plainWord_upward] at hl2
      obtain ⟨m, hm, e⟩ := exists_halfUp_eq (k := k) hl2 hl'
      exact ⟨m, hm, (Hom₂.mk_congr e).symm⟩
    | zero => exact ⟨0, zero_mem _, (Hom₂.mk_congr (map_zero (halfUp k α lam))).symm⟩
    | add η θ _ _ ihη ihθ =>
      obtain ⟨m, hm, rfl⟩ := ihη
      obtain ⟨n, hn, rfl⟩ := ihθ
      exact ⟨m + n, add_mem hm hn, (Hom₂.mk_congr (map_add (halfUp k α lam) m n)).symm⟩
    | smul r η _ ih =>
      obtain ⟨m, hm, rfl⟩ := ih
      exact ⟨r • m, Submodule.smul_mem _ r hm,
        (Hom₂.mk_congr (map_smul (halfUp k α lam) r m)).symm⟩
  · rintro ⟨m, hm, rfl⟩
    induction hm using Submodule.span_induction with
    | mem m hm =>
      obtain ⟨l, hl, rfl⟩ := hm
      exact Submodule.subset_span ⟨_, halfUp_prod_mem lam l, _, rfl⟩
    | zero =>
      exact Set.mem_of_eq_of_mem (Hom₂.mk_congr (map_zero (halfUp k α lam)))
        (zero_mem (upwardHoms k α h Q c x y lam mu hx hy))
    | add m n hm hn ihm ihn =>
      exact Set.mem_of_eq_of_mem (Hom₂.mk_congr (map_add (halfUp k α lam) m n)) (add_mem ihm ihn)
    | smul r m hm ihm =>
      exact Set.mem_of_eq_of_mem (Hom₂.mk_congr (map_smul (halfUp k α lam) r m))
        (Submodule.smul_mem _ r ihm)

variable {h Q c}

/-- The diagrams of upward strands from `E_x 1_λ` to `E_y 1_λ` are the image of the quiver Hecke
algebra `R(ν)` under the functor `ι_λ`. -/
theorem mem_upwardHoms_iff_exists_map (hdiag : ∀ s, Q s s = 0)
    (hsymm : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap 0 1) (Q s t))
    {ν : Multiset I} (hx' : (x : Multiset I) = ν) (hy' : (y : Multiset I) = ν)
    (η : U.word k α h Q c (x.map fun i => (1, i, 1)) lam mu hx ⟶
      U.word k α h Q c (y.map fun i => (1, i, 1)) lam mu hy) :
    η ∈ upwardHoms k α h Q c x y lam mu hx hy ↔
      ∃ d : (⟨B.word k Q x, hx'⟩ : ObjectProperty.FullSubcategory
          fun f : B.obj k Q ⟶ B.obj k Q => (f.1 : Multiset I) = ν) ⟶ ⟨B.word k Q y, hy'⟩,
        (upwardFunctor α h c lam (isRescaling_one Q) hdiag hsymm ν).map d ≍ η := by
  have hF {m : PreCell k I (HalfGen I)} (hm : m ∈ cells k (fun (_ : I) (a : Unit) => a)
      (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod () x y) :
      (upwardFunctor α h c lam (isRescaling_one Q) hdiag hsymm ν).map
        (ObjectProperty.homMk (cell (B.word k Q x) (B.word k Q y) m hm) :
          (⟨B.word k Q x, hx'⟩ : ObjectProperty.FullSubcategory _) ⟶ ⟨B.word k Q y, hy'⟩) ≍
      (cell (U.word k α h Q c _ lam mu hx) (U.word k α h Q c _ lam mu hy) _
        (halfUp_mem_cells_word h Q c hx hy hm) :
          U.word k α h Q c _ lam mu hx ⟶ U.word k α h Q c _ lam mu hy) := by
    rw [upwardFunctor_eq]
    exact cell_heq
      (f := (rescaledStrands α h c lam ν (isRescaling_one Q) hdiag hsymm).obj ⟨B.word k Q x, hx'⟩)
      (g := (rescaledStrands α h c lam ν (isRescaling_one Q) hdiag hsymm).obj ⟨B.word k Q y, hy'⟩)
      (f' := U.word k α h Q c _ lam _ hx) (g' := U.word k α h Q c _ lam _ hy)
      (m := halfUp k α lam (rescale (HalfGen.unit 1 1) m)) (m' := halfUp k α lam m)
      (by rw [← hx, ← hx', Multiset.map_coe, Multiset.sum_coe]
          simp [QuantumGroup.Udot.wtDiv, Function.comp_def])
      (plainWord_upward x).symm (plainWord_upward y).symm (by rw [rescale_unit_one])
  rw [mem_upwardHoms_iff_exists_halfUp]
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact ⟨_, hF hm⟩
  · rintro ⟨d, hd⟩
    obtain ⟨m, hm, hm'⟩ := exists_cell d.hom
    obtain rfl : d = (ObjectProperty.homMk (cell (B.word k Q x) (B.word k Q y) m hm) :
        (⟨B.word k Q x, hx'⟩ : ObjectProperty.FullSubcategory _) ⟶ ⟨B.word k Q y, hy'⟩) :=
      ObjectProperty.hom_ext _ hm'
    exact ⟨m, hm, (eq_of_heq ((hF hm).symm.trans hd)).symm⟩

end Upward

/-- In the 2-category of `sl₂` the clockwise bubble with one dot in the region `1` is not a diagram
of upward strands. -/
theorem dottedBubbles_notMem_upwardHoms [Nontrivial k]
    (Q : Unit → Unit → MvPolynomial (Fin 2) k)
    (hx : (1 : ℤ) + QuantumGroup.Udot.wtDiv RankOne.root
      (([] : List Unit).map fun i => (1, i, 1)) = 1) :
    (U.dottedBubbles k RankOne.root RankOne.coroot Q (fun _ _ => 1) () 1).1.1 1 ∉
      upwardHoms k RankOne.root RankOne.coroot Q (fun _ _ => 1) [] [] 1 1 hx hx := by
  intro h1
  rw [upwardHoms_nil] at h1
  have h2 : ∃ r : k, r • 𝟙 (𝟙 (U.obj k RankOne.root RankOne.coroot Q (fun _ _ => 1) 1)) =
      (U.dottedBubbles k RankOne.root RankOne.coroot Q (fun _ _ => 1) () 1).1.1 1 := by
    exact Submodule.mem_span_singleton.1 h1
  obtain ⟨r, h2⟩ := h2
  have h3 (ξ : k) : r = ξ := by
    have h4 := (congrArg (RankOne.characterU Q 1 ξ _ _) h2).trans
      ((KacMoody.characterU_dottedBubbles k Q ξ 1).1.trans (pow_one ξ))
    rw [map_smul] at h4
    have h5 : RankOne.characterU Q 1 ξ _ _
        (𝟙 (𝟙 (U.obj k RankOne.root RankOne.coroot Q (fun _ _ => 1) 1))) = 1 :=
      character_id (RankOne.charHom_U Q 1 ξ) (Or.inr rfl)
    rwa [h5, smul_eq_mul, mul_one] at h4
  exact zero_ne_one ((h3 0).symm.trans (h3 1))

end Published3
