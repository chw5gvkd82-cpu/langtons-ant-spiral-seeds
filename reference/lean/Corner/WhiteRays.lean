import Corner.WhiteStart
import Corner.Clearance

/-! White-start claim in the opening paragraph. Compare the mask before
and after a block only on sites that can still be queried, including
all their forward translates. The board behind the ant may change. -/
namespace Corner.White
open Ant Bits

def travel (n : Nat) (z : Cell) : Cell :=
  (z.1-2*(n:Int),z.2-2*(n:Int))

def Need (q : Cell) := ∃ z, history z gate block ≠ [] ∧ ∃ n, q = travel n z

def test (z : Cell) :=
  inside z && (List.range 51).all (fun n =>
    bit after (plus delta (travel n z)) == bit before (travel n z))

set_option Elab.async false in
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
/-- At every site of the 104-step block the two observed masks agree
after translation, both there and on the next fifty translates. -/
theorem rays : allAt test gate block = true := by decide +kernel

/-- Every position read on this block belongs to the forward set. -/
theorem current (q : Cell) (h : history q gate block ≠ []) : Need q :=
  ⟨q,h,0,by simp [travel]⟩

/-- One more translate keeps us in the same forward set. -/
theorem later (q : Cell) (h : Need q) : Need (plus delta q) := by
  obtain ⟨z,hz,n,rfl⟩ := h
  refine ⟨z,hz,n+1,?_⟩
  simp only [travel,plus,delta,Prod.mk.injEq]
  constructor <;> omega

/-- The mask relation covers every forward translate. For n ≥ 51
both entries lie strictly to the left of the finite window. -/
theorem colors_agree (q : Cell) (h : Need q) :
    bit after (plus delta q) = bit before q := by
  obtain ⟨z,hz,n,rfl⟩ := h
  have good := checked rays z hz
  rw [test,Bool.and_eq_true] at good
  by_cases m : n < 51
  · exact eq_of_beq (List.all_eq_true.mp good.2 n (List.mem_range.mpr m))
  have b := of_decide_eq_true good.1
  have gone : inside (travel n z) = false := by
    unfold inside
    apply decide_eq_false
    simp only [travel]
    omega
  have distant : inside (plus delta (travel n z)) = false := by
    unfold inside
    apply decide_eq_false
    simp only [travel,delta,plus]
    omega
  simp [bit,gone,distant]

#print axioms rays
#print axioms current
#print axioms later
#print axioms colors_agree
end Corner.White
