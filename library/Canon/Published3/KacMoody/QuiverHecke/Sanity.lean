/-
Tests for the map from the arrows of Rouquier's category `B` to the quiver Hecke algebras.
-/
import Canon.Lemmas.KLR.Examples
import Canon.Lemmas.KacMoody.HalfKLRCorner
import Canon.Lemmas.Links3.KacMoody.HalfQuiverHecke
import Canon.Published3.KacMoody.QuiverHecke

/-!
# Tests for `Published3.KacMoody.toKLR`
-/

namespace Published3.KacMoody

universe u w

open CategoryTheory _root_.KacMoody PresentedBicategory KLRAlgebra Bicategory

variable {I : Type u} {k : Type w} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)
  {ν : Multiset I}

/-- The element of the arrow given by a linear combination of diagrams. -/
theorem toKLR_cell (i j : Seq ν) {m : PreCell k I (HalfGen I)}
    (hm : m ∈ cells k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom
      HalfGen.cod () (List.ofFn i) (List.ofFn j)) :
    toKLR Q i j (cell (B.word k Q (List.ofFn i)) (B.word k Q (List.ofFn j)) m hm) =
      (diagramElement Q ν m).unop * idem Q i :=
  rfl

/-- The identity of `E_i` goes to the idempotent `1_i`. -/
theorem toKLR_id (i : Seq ν) : toKLR Q i i (𝟙 (B.word k Q (List.ofFn i))) = idem Q i := by
  refine (toKLR_cell Q i i (one_mem_cells _ _)).trans ?_
  rw [map_one, MulOpposite.unop_one, one_mul]

/-- The element of a combination of diagrams from `E_i` to `E_j` lies in `1_j R(ν) 1_i`. -/
theorem idem_mul_diagramElement_mul_idem {i j : Seq ν} {m : PreCell k I (HalfGen I)}
    (hm : m ∈ cells k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom
      HalfGen.cod () (List.ofFn i) (List.ofFn j)) :
    idem Q j * ((diagramElement Q ν m).unop * idem Q i) =
      (diagramElement Q ν m).unop * idem Q i := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    obtain ⟨j', hj', h⟩ := exists_diagramElement_mul_idem (Q := Q) d hd
    obtain rfl : j' = j := Seq.ext fun a => congrFun (List.ofFn_injective hj') a
    rw [h, ← mul_assoc, idem_mul_idem]
  | zero => simp
  | add m m' _ _ ih ih' => rw [map_add, MulOpposite.unop_add, add_mul, mul_add, ih, ih']
  | smul c m _ ih => rw [map_smul, MulOpposite.unop_smul, smul_mul_assoc, mul_smul_comm, ih]

/-- The arrows from `E_i` to `E_j` go to `1_j R(ν) 1_i`. -/
theorem idem_mul_toKLR_mul_idem (i j : Seq ν)
    (f : B.word k Q (List.ofFn i) ⟶ B.word k Q (List.ofFn j)) :
    idem Q j * toKLR Q i j f * idem Q i = toKLR Q i j f := by
  obtain ⟨m, hm, rfl⟩ := exists_cell f
  change idem Q j * ((diagramElement Q ν m).unop * idem Q i) * idem Q i =
    (diagramElement Q ν m).unop * idem Q i
  rw [idem_mul_diagramElement_mul_idem Q hm, mul_assoc, idem_mul_idem]

/-- A composite of arrows goes to the product, the element of the second arrow on the left. -/
theorem toKLR_comp (i j l : Seq ν) (f : B.word k Q (List.ofFn i) ⟶ B.word k Q (List.ofFn j))
    (g : B.word k Q (List.ofFn j) ⟶ B.word k Q (List.ofFn l)) :
    toKLR Q i l (f ≫ g) = toKLR Q j l g * toKLR Q i j f := by
  obtain ⟨m, hm, rfl⟩ := exists_cell f
  obtain ⟨n, hn, rfl⟩ := exists_cell g
  change (diagramElement Q ν (m * n)).unop * idem Q i =
    (diagramElement Q ν n).unop * idem Q j * ((diagramElement Q ν m).unop * idem Q i)
  rw [mul_assoc, idem_mul_diagramElement_mul_idem Q hm, map_mul, MulOpposite.unop_mul, mul_assoc]

/-- **The isomorphism of Rouquier**: the arrows from `E_i` to `E_j` are mapped bijectively onto the
part `1_j R(ν) 1_i` of the quiver Hecke algebra. -/
theorem bijOn_toKLR (i j : Seq ν) :
    Set.BijOn (toKLR Q i j) Set.univ {r | idem Q j * r * idem Q i = r} := by
  have h (f : B.word k Q (List.ofFn i) ⟶ B.word k Q (List.ofFn j)) :
      toKLR Q i j f = homKLR Q ν _ _ f := (Links.HalfQuiverHecke.halfKLR_eq_toKLR f).symm
  refine ⟨fun f _ => idem_mul_toKLR_mul_idem Q i j f, fun f _ g _ e => ?_, fun r hr => ?_⟩
  · rw [h, h] at e
    exact homKLR_injective i.coe_ofFn j.coe_ofFn e
  · obtain ⟨f, hf⟩ := exists_homKLR_eq (Q := Q) i.coe_ofFn j.coe_ofFn r
    refine ⟨f, trivial, (h f).trans (hf.trans ?_)⟩
    rwa [wordIdem_ofFn, wordIdem_ofFn]

/-- A dot between the words `u` and `v`, as the class of a diagram. -/
theorem eqToHom_dot_eqToHom {x : List I} (u v : List I) (s : I)
    (h : B.word k Q v ≫ B.E k Q s ≫ B.word k Q u = B.word k Q x)
    (hm : halfDot k u s v ∈ cells k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ())
      HalfGen.dom HalfGen.cod () x x) :
    eqToHom h.symm ≫ B.word k Q v ◁ (B.dot k Q s ▷ B.word k Q u) ≫ eqToHom h =
      cell (B.word k Q x) (B.word k Q x) (halfDot k u s v) hm := by
  erw [eqToHom_eq_cell, eqToHom_eq_cell]
  refine cell_congr (m := 1 * (whisk k [] v (whisk k u [] (halfDot k [] s [])) * 1)) ?_
  rw [one_mul, mul_one, whisk_whisk]
  simp [halfDot]

/-- A crossing between the words `u` and `v`, as the class of a diagram. -/
theorem eqToHom_cross_eqToHom {x y : List I} (u v : List I) (s t : I)
    (h : B.word k Q v ≫ (B.E k Q t ≫ B.E k Q s) ≫ B.word k Q u = B.word k Q x)
    (h' : B.word k Q v ≫ (B.E k Q s ≫ B.E k Q t) ≫ B.word k Q u = B.word k Q y)
    (hm : halfCross k u s t v ∈ cells k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ())
      HalfGen.dom HalfGen.cod () x y) :
    eqToHom h.symm ≫ B.word k Q v ◁ (B.cross k Q s t ▷ B.word k Q u) ≫ eqToHom h' =
      cell (B.word k Q x) (B.word k Q y) (halfCross k u s t v) hm := by
  erw [eqToHom_eq_cell, eqToHom_eq_cell]
  refine cell_congr (m := 1 * (whisk k [] v (whisk k u [] (halfCross k [] s t [])) * 1)) ?_
  rw [one_mul, mul_one, whisk_whisk]
  simp [halfCross]

/-- A dot on the strand of `E_i` with the word `u` on its left goes to `x_{a,i}`, where `a` is the
length of `u`. -/
theorem toKLR_dot (i : Seq ν) (a : Fin (Multiset.card ν)) (u v : List I) (s : I)
    (h : B.word k Q v ≫ B.E k Q s ≫ B.word k Q u = B.word k Q (List.ofFn i)) (ha : a = u.length) :
    toKLR Q i i (eqToHom h.symm ≫ B.word k Q v ◁ (B.dot k Q s ▷ B.word k Q u) ≫ eqToHom h) =
      dot Q a i := by
  have hx : List.ofFn i = u ++ [s] ++ v := (congrArg Subtype.val h).symm
  rw [eqToHom_dot_eqToHom Q u v s h (hx ▸ halfDot_mem_cells u s v), toKLR_cell, halfDot,
    diagramElement_ι, layerElement_dot a ha.symm]
  exact dotSum_mul_idem Q a i

/-- A crossing of the strands of `E_i` with the word `u` on their left goes to `τ_{a,i}`, where `a`
is the length of `u`. -/
theorem toKLR_cross (i : Seq ν) (a : Fin (Multiset.card ν - 1)) (u v : List I) (s t : I)
    (h : B.word k Q v ≫ (B.E k Q t ≫ B.E k Q s) ≫ B.word k Q u = B.word k Q (List.ofFn i))
    (h' : B.word k Q v ≫ (B.E k Q s ≫ B.E k Q t) ≫ B.word k Q u =
      B.word k Q (List.ofFn (i.swap a))) (ha : a = u.length) :
    toKLR Q i (i.swap a)
        (eqToHom h.symm ≫ B.word k Q v ◁ (B.cross k Q s t ▷ B.word k Q u) ≫ eqToHom h') =
      cross Q a i := by
  have hx : List.ofFn i = u ++ [s, t] ++ v := (congrArg Subtype.val h).symm
  have hy : List.ofFn (i.swap a) = u ++ [t, s] ++ v := (congrArg Subtype.val h').symm
  rw [eqToHom_cross_eqToHom Q u v s t h h' (hx ▸ hy ▸ halfCross_mem_cells u s t v), toKLR_cell,
    halfCross, diagramElement_ι, layerElement_cross a ha.symm]
  exact crossSum_mul_idem Q a i

/-- The maps `toKLR` are the only linear maps from the arrows to `R(ν)` that send composites to
products and have these values on the identities, the dots and the crossings. -/
theorem eq_toKLR
    (φ : ∀ i j : Seq ν,
      (B.word k Q (List.ofFn i) ⟶ B.word k Q (List.ofFn j)) →ₗ[k] KLRAlgebra Q ν)
    (hid : ∀ i, φ i i (𝟙 _) = idem Q i)
    (hcomp : ∀ i j l f g, φ i l (f ≫ g) = φ j l g * φ i j f)
    (hdot : ∀ (i : Seq ν) (a : Fin (Multiset.card ν)) (u v : List I) (s : I)
      (h : B.word k Q v ≫ B.E k Q s ≫ B.word k Q u = B.word k Q (List.ofFn i)), a = u.length →
      φ i i (eqToHom h.symm ≫ B.word k Q v ◁ (B.dot k Q s ▷ B.word k Q u) ≫ eqToHom h) =
        dot Q a i)
    (hcross : ∀ (i : Seq ν) (a : Fin (Multiset.card ν - 1)) (u v : List I) (s t : I)
      (h : B.word k Q v ≫ (B.E k Q t ≫ B.E k Q s) ≫ B.word k Q u = B.word k Q (List.ofFn i))
      (h' : B.word k Q v ≫ (B.E k Q s ≫ B.E k Q t) ≫ B.word k Q u =
        B.word k Q (List.ofFn (i.swap a))), a = u.length →
      φ i (i.swap a)
          (eqToHom h.symm ≫ B.word k Q v ◁ (B.cross k Q s t ▷ B.word k Q u) ≫ eqToHom h') =
        cross Q a i) : φ = toKLR Q := by
  have key (d : List (Layer I (HalfGen I))) (i j : Seq ν)
      (hd : IsDiag (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod
        () (List.ofFn i) (List.ofFn j) d) :
      φ i j (cell _ _ _ (prod_mem_cells hd)) = toKLR Q i j (cell _ _ _ (prod_mem_cells hd)) := by
    induction d generalizing i with
    | nil =>
      obtain rfl : i = j := Seq.ext fun a => congrFun (List.ofFn_injective hd) a
      exact (hid i).trans (toKLR_id Q i).symm
    | cons l d ih =>
      obtain ⟨u, ⟨s, _ | t⟩, v⟩ := l
      · obtain ⟨-, -, hx, hd'⟩ := hd
        have hl := (ofFn_eq_iff.1 hx).1
        have h : B.word k Q v ≫ B.E k Q s ≫ B.word k Q u = B.word k Q (List.ofFn i) :=
          Subtype.ext hx.symm
        have hm : halfDot k u s v ∈ cells k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ())
            HalfGen.dom HalfGen.cod () (List.ofFn i) (List.ofFn i) :=
          hx ▸ halfDot_mem_cells u s v
        have hd'' : IsDiag (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom
          HalfGen.cod () (List.ofFn i) (List.ofFn j) d := hx ▸ hd'
        have e := eqToHom_dot_eqToHom Q u v s h hm
        let a : Fin (Multiset.card ν) := ⟨u.length, by simp [HalfGen.dom] at hl; omega⟩
        refine (hcomp i i j (cell _ _ _ hm) (cell _ _ _ (prod_mem_cells hd''))).trans
          (Eq.trans ?_ (toKLR_comp Q i i j (cell _ _ _ hm) (cell _ _ _ (prod_mem_cells hd''))).symm)
        rw [ih i hd'', ← e, hdot i a u v s h rfl, toKLR_dot Q i a u v s h rfl]
      · obtain ⟨-, -, hx, hd'⟩ := hd
        obtain ⟨a, ha, -, -, hy⟩ := exists_position (s := s) (t := t) (u := u) (v := v)
          (by simpa [HalfGen.dom] using hx)
        have h : B.word k Q v ≫ (B.E k Q t ≫ B.E k Q s) ≫ B.word k Q u = B.word k Q (List.ofFn i) :=
          Subtype.ext hx.symm
        have hy' : List.ofFn (i.swap a) = u ++ [t, s] ++ v := by simpa using hy
        have h' : B.word k Q v ≫ (B.E k Q s ≫ B.E k Q t) ≫ B.word k Q u =
            B.word k Q (List.ofFn (i.swap a)) := Subtype.ext hy'.symm
        have hm : halfCross k u s t v ∈ cells k (fun (_ : I) (a : Unit) => a)
            (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod () (List.ofFn i)
            (List.ofFn (i.swap a)) := by
          rw [hx, hy']
          exact halfCross_mem_cells u s t v
        have hd'' : IsDiag (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom
          HalfGen.cod () (List.ofFn (i.swap a)) (List.ofFn j) d := hy' ▸ hd'
        have e := eqToHom_cross_eqToHom Q u v s t h h' hm
        refine (hcomp i (i.swap a) j (cell _ _ _ hm) (cell _ _ _ (prod_mem_cells hd''))).trans
          (Eq.trans ?_ (toKLR_comp Q i (i.swap a) j (cell _ _ _ hm)
            (cell _ _ _ (prod_mem_cells hd''))).symm)
        rw [ih _ hd'', ← e, hcross i a u v s t h h' ha, toKLR_cross Q i a u v s t h h' ha]
  funext i j
  ext f
  obtain ⟨m, hm, rfl⟩ := exists_cell f
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    exact key d i j hd
  | zero => exact (map_zero (φ i j)).trans (map_zero (toKLR Q i j)).symm
  | add m m' hm hm' ih ih' =>
    exact ((φ i j).map_add (cell _ _ m hm) (cell _ _ m' hm')).trans
      ((congrArg₂ (· + ·) ih ih').trans ((toKLR Q i j).map_add _ _).symm)
  | smul c m hm ih =>
    exact ((φ i j).map_smul c (cell _ _ m hm)).trans
      ((congrArg (c • ·) ih).trans ((toKLR Q i j).map_smul c _).symm)

end Published3.KacMoody
