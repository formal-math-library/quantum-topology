import Canon.Topology.Knot.Khovanov.Invariance

noncomputable section

namespace Khovanov.InvarianceFaceSquare

open CategoryTheory Limits

variable {I : Type} [DecidableEq I] [Fintype I] {B : Type*} [Category B] [Preadditive B]
  [HasFiniteBiproducts B] (W : SkewCube I B) {a b : I}

/-- The inclusion of the face complex sends the summand of `K` to the summand of
`K ∪ {a | u} ∪ {b | v}`. -/
@[reassoc]
lemma ι_faceInclusion (hab : a ≠ b) (u v : Bool) (m : ℤ)
    (K : {K : Finset {x // x ≠ a ∧ x ≠ b} // (K.card : ℤ) = m}) :
    biproduct.ι (fun K : {K : Finset {x // x ≠ a ∧ x ≠ b} // (K.card : ℤ) = m} =>
      (W.face a b u v).obj K.1) K ≫ W.faceInclusion hab u v m =
    biproduct.ι (fun L : {L : Finset I // (L.card : ℤ) = m + u.toNat + v.toNat} => W.obj L.1)
      ⟨(CommCube.squareFace a b u v).obj K.1, by rw [SkewCube.card_squareFace_obj hab, K.2]⟩ :=
  biproduct.ι_desc _ _

/-- An `eqToHom` between two degrees of `C(W)` moves the inclusion of a summand to the inclusion of
the same vertex. -/
@[reassoc]
lemma ι_eqToHom_complexX {n n' : ℤ} (h : n = n') (L : {L : Finset I // (L.card : ℤ) = n}) :
    biproduct.ι (fun L : {L : Finset I // (L.card : ℤ) = n} => W.obj L.1) L ≫
      eqToHom (congrArg W.complexX h) =
    biproduct.ι (fun L : {L : Finset I // (L.card : ℤ) = n'} => W.obj L.1) ⟨L.1, h ▸ L.2⟩ := by
  subst h
  rw [eqToHom_refl, Category.comp_id]

/-- `ι_L ≫ π_L'` on `C^n(W)` is `eqToHom` for `L = L'` and `0` otherwise. -/
lemma ι_π_complexX {n : ℤ} (L L' : {L : Finset I // (L.card : ℤ) = n}) :
    biproduct.ι (fun L : {L : Finset I // (L.card : ℤ) = n} => W.obj L.1) L ≫
      biproduct.π (fun L : {L : Finset I // (L.card : ℤ) = n} => W.obj L.1) L' =
    if h : L.1 = L'.1 then eqToHom (congrArg W.obj h) else 0 := by
  rw [biproduct.ι_π]
  by_cases h : L = L'
  · subst h; rw [dif_pos rfl, dif_pos rfl]
  · rw [dif_neg h, dif_neg (fun h' => h (Subtype.ext h'))]

/-- The component at the vertex `L'` of `C(W)` of the summand of `K` in the face complex, carried
into `C(W)` and moved to another degree: `eqToHom` if `L' = K ∪ {a | u} ∪ {b | v}`, else `0`. -/
lemma ι_faceInclusion_eqToHom_π (hab : a ≠ b) (u v : Bool) {m m' : ℤ}
    (e : m + u.toNat + v.toNat = m')
    (K : {K : Finset {x // x ≠ a ∧ x ≠ b} // (K.card : ℤ) = m})
    (L' : {L : Finset I // (L.card : ℤ) = m'}) :
    biproduct.ι (fun K : {K : Finset {x // x ≠ a ∧ x ≠ b} // (K.card : ℤ) = m} =>
      (W.face a b u v).obj K.1) K ≫ W.faceInclusion hab u v m ≫
        eqToHom (congrArg W.complexX e) ≫
          biproduct.π (fun L : {L : Finset I // (L.card : ℤ) = m'} => W.obj L.1) L' =
      if h : (CommCube.squareFace a b u v).obj K.1 = L'.1 then
        eqToHom (congrArg W.obj h) else 0 := by
  erw [ι_faceInclusion_assoc, ι_eqToHom_complexX_assoc W e, ι_π_complexX]

omit [Fintype I] in
/-- `ι_K ≫ d ≫ g` on the complex of a skew cube, as a sum over the vertices of the next degree. -/
lemma ι_complexD_comp {J : Type} [DecidableEq J] [Fintype J] (X : SkewCube J B) (n : ℤ)
    (K : {K : Finset J // (K.card : ℤ) = n}) {Z : B} (g : X.complexX (n + 1) ⟶ Z) :
    biproduct.ι (fun K : {K : Finset J // (K.card : ℤ) = n} => X.obj K.1) K ≫
        X.complexD n ≫ g =
      ∑ K' : {K : Finset J // (K.card : ℤ) = n + 1}, (∑ x, X.edge x K.1 K'.1) ≫
        biproduct.ι (fun K : {K : Finset J // (K.card : ℤ) = n + 1} => X.obj K.1) K' ≫ g := by
  rw [SkewCube.complexD, biproduct.matrix, biproduct.ι_desc_assoc, biproduct.lift_eq,
    Preadditive.sum_comp]
  simp only [Category.assoc]

/-- `faceHomA` on the face `∗0v` is `ξ_a` of `W` on every vertex. -/
lemma faceHomA_f (hab : a ≠ b) (v : Bool) (m : ℤ) : (W.faceHomA hab v).f m =
    biproduct.map (f := fun K : {K : Finset {x // x ≠ a ∧ x ≠ b} // (K.card : ℤ) = m} =>
        (W.face a b false v).obj K.1)
      (g := fun K => (W.face a b true v).obj K.1) fun K =>
      W.map _ a (SkewCube.left_notMem_squareFace_obj hab v K.1) ≫
        eqToHom (congrArg W.obj (SkewCube.insert_left_squareFace_obj v K.1)) :=
  rfl

omit [DecidableEq I] [Fintype I] in
/-- The degree `n + 1 + v` of the summand `∗1v` is the degree `(n + 0 + v) + 1`. -/
lemma deg_left (n : ℤ) (v : Bool) :
    n + (true.toNat : ℤ) + (v.toNat : ℤ) = n + 0 + v.toNat + 1 := by
  rw [Bool.toNat_true, Nat.cast_one]
  ring

omit [DecidableEq I] [Fintype I] in
/-- The degree `(m + 1) + u + v` is the degree `(m + u + v) + 1`. -/
lemma deg_succ (m : ℤ) (u v : Bool) :
    m + 1 + (u.toNat : ℤ) + (v.toNat : ℤ) = m + u.toNat + v.toNat + 1 := by
  ring

end Khovanov.InvarianceFaceSquare

end
