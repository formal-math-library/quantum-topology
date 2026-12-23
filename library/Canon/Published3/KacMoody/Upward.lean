/-
The quiver Hecke algebras as 2-morphisms between upward strands.
-/
import Canon.KacMoody.DividedPower.Idempotent
import Canon.Lemmas.KacMoody.HalfGeneration
import Canon.Lemmas.KacMoody.RescaledLift
import Canon.Published3.KacMoody.BubblePolynomial
import Canon.Published3.KacMoody.BubbleSlide

/-!
# The quiver Hecke algebras as 2-morphisms between upward strands

A diagram of a quiver Hecke algebra `R(ν)` consists of dots and crossings of coloured strands. With
all strands oriented upwards, and with the region on its right labelled by a weight `λ`, it is a
2-morphism between products of the generating 1-morphisms `E_s` in the 2-category of Khovanov and
Lauda (`KacMoody.U`), where it can be placed to the left of bubbles. The dots and the crossings can
be multiplied by units that respect the quiver Hecke relations.

* `Published3.KacMoody.upwardFunctor`: the functor from `R(ν)` to the 1-morphisms from `λ` to
  `λ + ν_X` that adds upward orientations.
* `Published3.KacMoody.upward`: the linear map from the elements of `R(ν)` between two sequences `i`
  and `j` and the polynomials in the bubbles to the 2-morphisms `E_i 1_λ → E_j 1_λ`.

The elements of `R(ν)` between two sequences of content `ν` are the arrows between the products
`E_i` and `E_j` of Rouquier's category `B` (`KacMoody.B`). The functor exists when the matrix `Q` of
the 2-category is zero on the diagonal and `Q_ts(u, v) = Q_st(v, u)`, as for the matrices of the
sources.
-/

universe u v w

open CategoryTheory PresentedBicategory Bicategory

namespace Published3.KacMoody

open _root_.KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] (α : I → X)
  (h : I → X →+ ℤ) (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ)
  [Fact (IsBubbleCompatible α h Q c)] (lam : X)

/-- The 1-morphism `E_i 1_λ = E_{i₁} ⋯ E_{iₙ} 1_λ` for a sequence `i` of colours. It leads from the
weight `λ` to the sum of `λ` and the simple roots of `i`. -/
def upStrands (i : List I) : U.obj k α h Q c lam ⟶ U.obj k α h Q c (lam + (i.map α).sum) :=
  U.word k α h Q c (i.map fun s => (1, s, 1)) lam _
    (by simp [QuantumGroup.Udot.wtDiv, Function.comp_def])

/-- The units `a_s` of the dots `x_s` and `b_st` of the crossings `τ_st` turn the quiver Hecke
relations with the matrix `P` into those with the matrix `Q`: they satisfy `a_s b_ss = 1`, and
`P_st(a_s u, a_t v) = b_st b_ts Q_st(u, v)` for `s ≠ t`. -/
def IsRescaling (a : I → kˣ) (b : I → I → kˣ) (P Q : I → I → MvPolynomial (Fin 2) k) : Prop :=
  (∀ s, a s * b s s = 1) ∧ ∀ s t, s ≠ t →
    MvPolynomial.aeval ![MvPolynomial.C (a s : k) * MvPolynomial.X 0,
        MvPolynomial.C (a t : k) * MvPolynomial.X 1] (P s t) =
      MvPolynomial.C ((b s t * b t s : kˣ) : k) * Q s t

/-- The functor `F` on `R(ν)` adds upward orientations to the diagrams and multiplies them by the
units `a_s` of the dots and `b_st` of the crossings: it is linear, it sends a sequence `i` to
`E_i 1_λ`, and it sends the dot on the strand of colour `s` between sequences `u` and `v` to `a_s`
times the dot on the upward strand, and the crossing of the strands of colours `s` and `t` to `b_st`
times the crossing of the upward strands. -/
def IsUpward (a : I → kˣ) (b : I → I → kˣ) {P : I → I → MvPolynomial (Fin 2) k} {ν : Multiset I}
    (F : ObjectProperty.FullSubcategory (fun f : B.obj k P ⟶ B.obj k P => (f.1 : Multiset I) = ν) ⥤
      (U.obj k α h Q c lam ⟶ U.obj k α h Q c (lam + (ν.map α).sum))) : Prop :=
  F.Additive ∧ F.Linear k ∧ (∀ f, F.obj f ≍ upStrands α h Q c lam f.obj.1) ∧
    (∀ u s v hν, F.map (ObjectProperty.homMk (B.word k P v ◁ B.dot k P s ▷ B.word k P u) :
        (⟨_, hν⟩ : ObjectProperty.FullSubcategory _) ⟶ ⟨_, hν⟩) ≍
      (a s : k) • upStrands α h Q c lam v ◁ U.dot k α h Q c s (lam + (v.map α).sum) ▷
        upStrands α h Q c _ u) ∧
    ∀ u s t v hν hν', F.map (ObjectProperty.homMk (B.word k P v ◁ B.cross k P s t ▷ B.word k P u) :
        (⟨_, hν⟩ : ObjectProperty.FullSubcategory _) ⟶ ⟨_, hν'⟩) ≍
      (b s t : k) • upStrands α h Q c lam v ◁ U.cross k α h Q c s t (lam + (v.map α).sum) ▷
        upStrands α h Q c _ u

variable {α h Q c lam}

/-- The word of `E_i 1_λ`. -/
theorem upStrands_val (i : List I) : (upStrands α h Q c lam i).1 = upWord i := by
  induction i with
  | nil => rfl
  | cons s i ih => exact congrArg (List.cons (1, s)) ih

/-- The weight to which upward strands lead. -/
theorem wordAct_upWord (i : List I) : wordAct (act α) (upWord i) lam = lam + (i.map α).sum := by
  induction i with
  | nil => simp
  | cons s i ih => simp [ih, act, add_comm (α s), add_assoc]

/-- 1-morphisms with the same word. -/
theorem hom_heq {mu nu : X} {f : U.obj k α h Q c lam ⟶ U.obj k α h Q c mu}
    {f' : U.obj k α h Q c lam ⟶ U.obj k α h Q c nu} (e : mu = nu) (hf : f.1 = f'.1) : f ≍ f' := by
  subst e
  exact heq_of_eq (Subtype.ext hf)

/-- The classes of a combination of diagrams between 1-morphisms with the same words. -/
theorem cell_heq {mu nu : X} {f g : U.obj k α h Q c lam ⟶ U.obj k α h Q c mu}
    {f' g' : U.obj k α h Q c lam ⟶ U.obj k α h Q c nu} (e : mu = nu) (hf : f.1 = f'.1)
    (hg : g.1 = g'.1) {m m' : PreCell k (Letter I) (Gen I X (LeftGen I X))} (hm : m = m')
    {hc : m ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam f.1 g.1}
    {hc' : m' ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam f'.1
      g'.1} : (cell f g m hc : f ⟶ g) ≍ (cell f' g' m' hc' : f' ⟶ g') := by
  subst e hm
  obtain rfl : f = f' := Subtype.ext hf
  obtain rfl : g = g' := Subtype.ext hg
  rfl

variable {a : I → kˣ} {b : I → I → kˣ} {P : I → I → MvPolynomial (Fin 2) k} {ν : Multiset I}

/-- The weight to which the sequences of content `ν` lead. -/
theorem wordAct_upWord_of_eq {i : List I} (hi : (i : Multiset I) = ν) :
    wordAct (act α) (upWord i) lam = lam + (ν.map α).sum := by
  rw [wordAct_upWord, ← hi, Multiset.map_coe, Multiset.sum_coe]

variable (α h c lam ν) in
/-- The functor that adds upward orientations, in terms of the classes of diagrams. -/
def rescaledStrands (hab : IsRescaling a b P Q) (hdiag : ∀ s, Q s s = 0)
    (hsymm : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap 0 1) (Q s t)) :
    ObjectProperty.FullSubcategory (fun f : B.obj k P ⟶ B.obj k P => (f.1 : Multiset I) = ν) ⥤
      (U.obj k α h Q c lam ⟶ U.obj k α h Q c (lam + (ν.map α).sum)) :=
  B.rescaledUp (rescaling_halfRel hab.1 hab.2) hdiag hsymm (fun _ _ _ => Set.subset_union_left)
    fun _ hf => wordAct_upWord_of_eq hf

/-- The functor given by the classes of diagrams adds upward orientations. -/
theorem isUpward_rescaledStrands (hab : IsRescaling a b P Q) (hdiag : ∀ s, Q s s = 0)
    (hsymm : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap 0 1) (Q s t)) :
    IsUpward α h Q c lam a b (rescaledStrands α h c lam ν hab hdiag hsymm) := by
  let F := rescaledStrands α h c lam ν hab hdiag hsymm
  have hν {i : List I} (hi : (i : Multiset I) = ν) : (ν.map α).sum = (i.map α).sum := by
    rw [← hi, Multiset.map_coe, Multiset.sum_coe]
  refine ⟨⟨?_⟩, ⟨?_⟩, fun f => ?_, fun u s v hs => ?_, fun u s t v hs hs' => ?_⟩
  · intro f g d e
    exact map_add (B.rescaledUpHom₂ _ hdiag hsymm _ lam f.obj.1 g.obj.1) d.hom e.hom
  · intro f g d r
    exact map_smul (B.rescaledUpHom₂ _ hdiag hsymm _ lam f.obj.1 g.obj.1) r d.hom
  · exact hom_heq (by rw [hν f.property]) (upStrands_val _).symm
  · have e1 : upWord (u ++ [s] ++ v) = (upStrands α h Q c (lam + (v.map α).sum + α s) u).1 ++
        [(1, s)] ++ (upStrands α h Q c lam v).1 := by
      simp [upStrands_val]
    refine (heq_of_eq (B.rescaledUpHom₂_dot (rescaling_halfRel hab.1 hab.2) hdiag hsymm
      (fun _ _ _ => Set.subset_union_left) u s v)).trans ?_
    rw [U.dot_eq_cell]
    refine cell_heq (f := F.obj ⟨_, hs⟩) (g := F.obj ⟨_, hs⟩)
      (f' := upStrands α h Q c lam v ≫ U.E k α h Q c s _ _ rfl ≫ upStrands α h Q c _ u)
      (g' := upStrands α h Q c lam v ≫ U.E k α h Q c s _ _ rfl ≫ upStrands α h Q c _ u)
      (m := (a s : k) • gen k α lam (upWord u) (Gen.dot s) (upWord v))
      (m' := (a s : k) • whisk k [] (upStrands α h Q c lam v).1
        (whisk k (upStrands α h Q c (lam + (v.map α).sum + α s) u).1 []
          (gen k α (lam + (v.map α).sum) [] (Gen.dot s) []))) ?_ e1 e1 ?_
    · rw [hν (i := u ++ [s] ++ v) hs]
      simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil]
      abel
    · simp [upStrands_val, gen, wordAct_upWord]
  · have e1 : upWord (u ++ [s, t] ++ v) =
        (upStrands α h Q c (lam + (v.map α).sum + α t + α s) u).1 ++ [(1, s), (1, t)] ++
          (upStrands α h Q c lam v).1 := by
      simp [upStrands_val]
    have e2 : upWord (u ++ [t, s] ++ v) =
        (upStrands α h Q c (lam + (v.map α).sum + α t + α s) u).1 ++ [(1, t), (1, s)] ++
          (upStrands α h Q c lam v).1 := by
      simp [upStrands_val]
    refine (heq_of_eq (B.rescaledUpHom₂_cross (rescaling_halfRel hab.1 hab.2) hdiag hsymm
      (fun _ _ _ => Set.subset_union_left) u s t v)).trans ?_
    rw [U.cross_eq_cell]
    refine cell_heq (f := F.obj ⟨_, hs⟩) (g := F.obj ⟨_, hs'⟩)
      (f' := upStrands α h Q c lam v ≫ (U.E k α h Q c t _ _ rfl ≫ U.E k α h Q c s _ _ rfl) ≫
        upStrands α h Q c _ u)
      (g' := upStrands α h Q c lam v ≫ ((U.E k α h Q c s _ _ rfl ≫ U.E k α h Q c t _ _ rfl) ≫
        eqToHom (congrArg (U.obj k α h Q c) (add_right_comm _ (α s) (α t)))) ≫
        upStrands α h Q c _ u)
      (m := (b s t : k) • gen k α lam (upWord u) (Gen.cross s t) (upWord v))
      (m' := (b s t : k) • whisk k [] (upStrands α h Q c lam v).1
        (whisk k (upStrands α h Q c (lam + (v.map α).sum + α t + α s) u).1 []
          (gen k α (lam + (v.map α).sum) [] (Gen.cross s t) []))) ?_ e1 ?_ ?_
    · rw [hν (i := u ++ [s, t] ++ v) hs]
      simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil]
      abel
    · exact e2.trans (congrArg (fun l => (upStrands α h Q c _ u).1 ++ (l ++ [(1, t), (1, s)]) ++
        (upStrands α h Q c lam v).1) (eqToHom_val _).symm)
    · simp [upStrands_val, gen, wordAct_upWord]

/-- There is exactly one functor on `R(ν)` that adds upward orientations and multiplies the diagrams
by the units of their dots and crossings. -/
theorem existsUnique_isUpward (hab : IsRescaling a b P Q) (hdiag : ∀ s, Q s s = 0)
    (hsymm : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap 0 1) (Q s t)) :
    ∃! F : ObjectProperty.FullSubcategory
        (fun f : B.obj k P ⟶ B.obj k P => (f.1 : Multiset I) = ν) ⥤
          (U.obj k α h Q c lam ⟶ U.obj k α h Q c (lam + (ν.map α).sum)),
      IsUpward α h Q c lam a b F := by
  refine existsUnique_of_exists_of_unique ⟨_, isUpward_rescaledStrands hab hdiag hsymm⟩ ?_
  rintro F G ⟨_, _, hF1, hF2, hF3⟩ ⟨_, _, hG1, hG2, hG3⟩
  refine B.functor_ext (fun u s t v hs => hs ▸ Multiset.coe_eq_coe.2 ?_)
    (fun f => eq_of_heq ((hF1 f).trans (hG1 f).symm))
    (fun u s v hs => (hF2 u s v hs).trans (hG2 u s v hs).symm)
    fun u s t v hs => (hF3 u s t v hs _).trans (hG3 u s t v hs _).symm
  exact ((List.Perm.swap s t []).append_left u).append_right v

variable (α h c lam)

/-- The functor `ι_λ` of (4.18), from the quiver Hecke algebra `R(ν)`, seen as a category whose
objects are the sequences of content `ν`, to the 1-morphisms from `λ` to `λ + ν_X` of the 2-category
of Khovanov and Lauda, where `ν_X` is the sum of the simple roots of `ν`. It sends a sequence `i` to
`E_i 1_λ`. It adds upward orientations to the diagrams and multiplies them by the unit `a_s` for
each dot on a strand of colour `s` and by the unit `b_st` for each crossing of a strand of colour
`s` with a strand of colour `t` on its right. The matrices `P` and `Q` are those of the relations
of `R(ν)` and of the 2-category.

See more: khovanov-lauda-iii p.57
See more: khovanov-lauda-iii p.58
See more: rouquier-2-kac-moody p.34
Convention: the arrows of `B` between the words of content `ν` are the elements of `R(ν)`. The units are those of the source for `sl_n` when `a_i = (-1)^i`, `b_ij = (-1)^j` for `j = i` and `j = i + 1`, and `b_ij = 1` otherwise; all units that respect the relations are allowed, and any `Q` with `Q_ss = 0` and `Q_ts(u, v) = Q_st(v, u)`. -/
noncomputable def upwardFunctor (hab : IsRescaling a b P Q) (hdiag : ∀ s, Q s s = 0)
    (hsymm : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap 0 1) (Q s t)) (ν : Multiset I) :
    ObjectProperty.FullSubcategory (fun f : B.obj k P ⟶ B.obj k P => (f.1 : Multiset I) = ν) ⥤
      (U.obj k α h Q c lam ⟶ U.obj k α h Q c (lam + (ν.map α).sum)) :=
  (existsUnique_isUpward hab hdiag hsymm).choose

variable {α h c lam}

/-- The functor `ι_λ` adds upward orientations and multiplies the diagrams by the units. -/
theorem isUpward_upwardFunctor (hab : IsRescaling a b P Q) (hdiag : ∀ s, Q s s = 0)
    (hsymm : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap 0 1) (Q s t)) :
    IsUpward α h Q c lam a b (upwardFunctor α h c lam hab hdiag hsymm ν) :=
  (existsUnique_isUpward hab hdiag hsymm).choose_spec.1

instance (hab : IsRescaling a b P Q) (hdiag : ∀ s, Q s s = 0)
    (hsymm : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap 0 1) (Q s t)) :
    (upwardFunctor α h c lam hab hdiag hsymm ν).Additive :=
  (isUpward_upwardFunctor hab hdiag hsymm).1

instance (hab : IsRescaling a b P Q) (hdiag : ∀ s, Q s s = 0)
    (hsymm : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap 0 1) (Q s t)) :
    (upwardFunctor α h c lam hab hdiag hsymm ν).Linear k :=
  (isUpward_upwardFunctor hab hdiag hsymm).2.1

/-- The trivial units respect the relations. -/
theorem isRescaling_one (Q : I → I → MvPolynomial (Fin 2) k) : IsRescaling 1 1 Q Q := by
  refine ⟨fun s => one_mul 1, fun s t _ => ?_⟩
  ext m
  rw [KLRAlgebra.coeff_aeval_C_mul_X, MvPolynomial.coeff_C_mul]
  simp

/-- The linear map that draws the closed diagrams of a region on the right of a 1-morphism `f`, in
the 2-category of Khovanov and Lauda. -/
def drawRightMap {mu : X} (f : U.obj k α h Q c lam ⟶ U.obj k α h Q c mu) :
    End (𝟙 (U.obj k α h Q c lam)) →ₗ[k] (f ⟶ f) where
  toFun := drawRight f
  map_add' s t := by
    have e : Bicategory.whiskerRight (End.asHom s + End.asHom t) f =
        Bicategory.whiskerRight (End.asHom s) f + Bicategory.whiskerRight (End.asHom t) f :=
      Hom₂.whisker_add f.1 [] rfl (List.append_nil _) (List.append_nil _) s t
    rw [drawRight, e, Iso.conj_apply, Preadditive.add_comp, Preadditive.comp_add]
    rfl
  map_smul' r s := by
    have e : Bicategory.whiskerRight (r • End.asHom s) f =
        r • Bicategory.whiskerRight (End.asHom s) f :=
      Hom₂.whisker_smul f.1 [] rfl (List.append_nil _) (List.append_nil _) r s
    rw [drawRight, e, Iso.conj_apply, Linear.smul_comp, Linear.comp_smul]
    rfl

open scoped TensorProduct in
/-- The linear map `φ_{i,j,λ}` of (3.28) from `_jR(ν)_i ⊗ Π_λ` to the 2-morphisms from `E_i 1_λ` to
`E_j 1_λ` of the 2-category `U` of Khovanov and Lauda, for two sequences `i` and `j` of content `ν`.
It sends `d ⊗ p`, for an element `d` of `R(ν)` from `i` to `j` and a polynomial `p` in the bubbles
of the region `λ`, to the diagram `d` with upward orientations, placed to the left of the bubbles
of `p`.

See more: khovanov-lauda-iii p.29
See more: khovanov-lauda-iii p.30
See more: rouquier-2-kac-moody p.34
Convention: a diagram of `R(ν)` from `i` to `j` is an arrow `E_i → E_j` of `B`, and `Π_λ` is the polynomial ring of `evalBubbles`; any `Q` with `Q_ss = 0` and `Q_ts(u, v) = Q_st(v, u)` is allowed. -/
noncomputable def upward (hdiag : ∀ s, Q s s = 0)
    (hsymm : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap 0 1) (Q s t))
    (i j : ObjectProperty.FullSubcategory fun f : B.obj k Q ⟶ B.obj k Q => (f.1 : Multiset I) = ν) :
    (i ⟶ j) ⊗[k] MvPolynomial (I × ℕ+) k →ₗ[k]
      ((upwardFunctor α h c lam (isRescaling_one Q) hdiag hsymm ν).obj i ⟶
        (upwardFunctor α h c lam (isRescaling_one Q) hdiag hsymm ν).obj j) :=
  TensorProduct.lift ((Linear.comp _ _ _).compl₁₂
    ((upwardFunctor α h c lam (isRescaling_one Q) hdiag hsymm ν).mapLinearMap k)
    (drawRightMap _ ∘ₗ (evalBubbles k α h Q c lam).toLinearMap))

end Published3.KacMoody
