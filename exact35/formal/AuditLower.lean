import Lower

open Renju.Lower
#check lowerEleven
#check throughTen
#check lowerThirteen
#check lowerFifteen
#check throughFourteen
#check Example.through33
#check Example.atPosition
#check Median.through33
#check Median.atPosition
#check guarantee_iff
#check singleDefense
#check sharpOfBook
#check keyCount
#check counts
#check afterRemaining
#print axioms done
#print axioms Rows.run_sound
#print axioms Rows.remaining
#print axioms afterRemaining
#print axioms Guard.extend
#print axioms splitBranches
#print axioms explicitFoul
#print axioms pairMask_sound
#print axioms Reader.sound
#print axioms guarantee_iff
#print axioms lowerEleven
#print axioms Windows.remove
#print axioms Three.group_sound
#print axioms fourthTurn_sound
#print axioms lowerThirteen
#print axioms lowerFifteen
#print axioms throughFourteen
#print axioms Example.through33
#print axioms Example.atPosition
#print axioms Median.atPosition
#print axioms Median.through33
#print axioms Fork.valid_sound
#print axioms sharpOfBook

-- Reject malformed replies and lines that stop short of the required number of turns.
example : Reader.walk (ByteArray.mk #[1,5,5]) 14 0 Example.black Example.white = false := by
  native_decide
example : Reader.walk (ByteArray.mk #[0]) 14 0 Example.black Example.white = false := by
  native_decide
example : Reader.walk (ByteArray.mk #[3,254,0,0,0]) 14 0 Example.black Example.white = false := by
  native_decide
example : Reader.walk (ByteArray.mk #[2,112,0,0,0]) 14 0 Example.black Example.white = false := by
  native_decide
