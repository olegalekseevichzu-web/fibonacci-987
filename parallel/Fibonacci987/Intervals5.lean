import Fibonacci987.SuffixCore
-- Split from @vincentkoc's suffix sieve for A273003 for parallel kernel verification.
open FibSuffix FibRunner FibAffine FibHost FibChain FibSlices

namespace LowTwo
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_5 : part (5912*10^154) (591796194074736023*10^147) 179 (tree root0) 0 = true := by decide +kernel
end LowTwo

namespace LowThree
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_1 : part (11*10^33) (1001*10^47) 114 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_8 : part (591796194079*10^58) (5917961999817*10^59) 114 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_15 : part (59179619407965309917*10^61) (591796686761921*10^67) 114 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_22 : part (59179619407473104524415691931*10^59) (59129888126970185439057847727*10^60) 114 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_29 : part (5917961442444555257468080092749*10^62) (59179619407965309912399*10^70) 114 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_36 : part (5917961442444*10^84) (591796194074736028277123243994004925339*10^58) 114 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_43 : part (59179619407473602827220627105435658*10^65) (5419*10^97) 114 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_50 : part (5917961940747360282722062715287891254552048580000001*10^51) (596614166915483488*10^85) 114 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_57 : part (591796194074238715467744441723923478974099137121*10^58) (591796194074736028272779605605650741403173968689001*10^55) 114 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_64 : part (5917961940747360230175377915*10^80) (93493389049472146022556965153825283395471071394129*10^58) 114 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_71 : part (59179668671*10^99) (591796194079420624594270133*10^84) 114 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_78 : part (54*10^111) (591796142418054757514999153552072455591959259616667558*10^59) 114 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_85 : part (5966198434393202021537064694099497907999562104591446531*10^59) (10^114) 114 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a6_0 : part 0 (10^114) 114 (tree root6) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a10_0 : part 0 (10^114) 114 (tree root10) 0 = true := by decide +kernel
end LowThree

namespace LowFour
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_6 : part (10000001000001*10^14) 100000000000000000001000000100 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_13 : part (100000000000000000001000001*10^10) (10000000000000000000001*10^15) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_20 : part (500000000000000000000000010000001*10^9) (50000000000000000000002*10^19) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_27 : part (50000000001000000000000000000001*10^10) (500000000100000000000010000001*10^12) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_34 : part 500100000000000100000000000000000000000100 (50100000000000000001*10^22) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_41 : part (59100001*10^36) 59600000000001000000000000000000000000010000 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_48 : part (59179000000000001*10^29) (54196100000000000000000000001*10^18) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_55 : part (591796600000000000100000001*10^21) (54191603*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_62 : part (59179619401*10^39) (5917961990000000100000000001*10^22) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_69 : part (5912988817*10^42) (591796194020000000000000000000001000000001*10^10) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_76 : part (591796194079*10^41) (59179619407900001*10^36) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_83 : part (59179619998170000000000000000000000001*10^16) (54196182154311*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_90 : part (5419663067*10^46) (591746856480438*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_97 : part (591298881269701300000000000000000000000000000000001*10^6) (5917961442444550001*10^38) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_104 : part (5912988812697018000000000000000000000001*10^18) (59179614424445059*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_111 : part (54196680457121072500000000000000000000000001*10^15) (59174636478324359601*10^39) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_118 : part (59661416691548397*10^42) (54196680457121072010000000000000000001*10^22) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_125 : part (5917961940747852974000000000000000001*10^23) (5917966862636282875*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_132 : part (59179619407473602822000001001*10^32) (5917961940747360282700000000001*10^30) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_139 : part (5917911612163067*10^46) (59179619407423871546*10^42) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_146 : part (596614658612678453296*10^41) (54196680407395*10^49) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_153 : part (5917961940747360282727000000000000000100000000000001*10^11) (59179619407473602876490000000000000000000001*10^19) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_160 : part (5917911120466867656334301*10^39) (591796194024906737271*10^43) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_167 : part (59179619998170846071775*10^41) (59661416691548*10^50) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_174 : part (591796194074736023299172*10^41) (59179619407473602827220100000000000001*10^27) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_181 : part (934933392191916430290148*10^41) (541966804073907815174*10^45) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_188 : part (5917961940747360282722062000000000000000100001*10^20) (5917961940747360282722067000000000000000000000001*10^17) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_195 : part (93493871831*10^55) (541966809498181670847*10^46) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_202 : part (591796194074736028272206220000000000001000000000000001*10^13) (5917961940747360282722062700000000000000000001*10^21) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_209 : part (93493389049472146545402045*10^41) (54196680457121072*10^51) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_216 : part (591796194074736028266699551*10^41) (5917961940747360282722062710000000000001*10^28) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_223 : part (59179668676192119201927371*10^42) (59661465861267845329105655*10^42) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_230 : part (5917961940249067377796798733*10^41) (59179619407473104524415691930000000000001*10^28) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_237 : part (5917961940747852979817037401*10^41) (5917961945664332133479323997000000000000000000000001*10^17) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_244 : part (59174636428593*10^56) (59179111204668626733067302619*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_251 : part 5917961940747360282722062293900000000000000000000001000000000000000010 (59179619407473602827220622983*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_258 : part (5966141669154834889476254766*10^42) (9349338904947263824264*10^48) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_265 : part (591796194024906737779674618118*10^41) (5917961940747310452441512*10^46) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_272 : part (591796194074736028769815172306*10^41) (59179619407478529793192*10^48) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_279 : part (541966804571210720100057159239000000000000000000001*10^21) (59129888121*10^61) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_286 : part (5917961940747360232996411570591*10^41) (59179619407473602827227632971*10^43) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_293 : part (5917961940747852979812811062888*10^41) (59179619456145023*10^55) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_300 : part (58519057*10^65) (591298881269701854830661116*10^46) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_307 : part (591796194074736023296780207*10^46) (59179619407473602822064908894162*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_314 : part (59179619407473656919645311929444*10^41) (59179619407965309917039699726791*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_321 : part (541966804571210725313037696891208*10^41) (5912983839569958248661463*10^49) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_328 : part (59179619407467006*10^57) (591796194074736023012559746936363*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_335 : part (591796194074736023509239969060955*10^41) (59179619407473607228625138156977*10^42) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_342 : part (596619083986339*10^59) (9349338904947706309340761351401*10^43) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_349 : part (59179614424445500918941103514504*10^43) (5917961940249062112133302301433554*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_356 : part (5917961940747365917068565253065879*10^41) (5917961940747365917068565751368639000000000000000000000000000000000001*10^5) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_363 : part (5917961945664337867706921257099858*10^41) (5917961999817084429459*10^53) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_370 : part (59129888121997*10^62) (5916311388651*10^63) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_377 : part (59179619407473363135773311125343649*10^41) (591796194074783411857125858264724*10^43) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_384 : part (59179619407478346163823663720630278000000000000000000000000000000000001*10^5) (59179619407478346163872833947345479*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_391 : part (59179668676197843632748494485501325*10^41) (596614166915431358381372681125330490000000001*10^31) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_398 : part (591746364788977359730199736170780272*10^41) (591791112041421154376464356421747*10^44) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_405 : part (591796194079470454377410597044440246*10^41) (591796194079470454869167413494982363*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_412 : part (5917961940794704548757631825251*10^46) (591796194079470459742905792552484*10^44) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_419 : part (59179668676666591652208*10^54) (596614166910270476017851014090216724*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_426 : part (591746364267629282749292306583*10^48) (59179111251012563420942*10^55) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_433 : part (591796194548174690809126399360976172*10^42) (59179619454817917553446592553*10^49) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_440 : part (5917961945481796738372704399900327989000000000000001000000000000001*10^11) (5917961945481796738372704399900819686*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_447 : part (591796199465141678967359785617*10^48) (59179668624536427987378613753237026670000001*10^34) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_454 : part (59129883955022958276*10^59) (591298888725916*10^64) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_461 : part (59179614241805425926196763451883977627*10^41) (59179614241805474106801583929328373305*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_468 : part (5917961424180547575647205397325948111500000000000000000000000000001001*10^9) (5917961424180547575647205397325948111501*10^39) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_475 : part (5917961429008414964666*10^57) (591796142959911619489973460327*10^49) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_482 : part (934933848000226755651634210822767043220000000000000000000000000000000001*10^7) (983113562390713065*10^61) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_489 : part (591791421629731232422037718588532366*10^44) (591791924844352635375241*10^56) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_496 : part (59179192982733363240468040523067673*10^45) (591791929827333632404680455011216906918*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_503 : part (59179192982733363240950837904638303053*10^42) (591791929827333632453855518*10^53) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_510 : part (591791929876503877180185913129273*10^47) (591791978007573491927250993577729835537*10^41) 80 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a1_0 : part 0 (10^80) 80 (tree root1) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a5_2 : part (258519600047608204051690420402045529026*10^41) (258519671960324198666341749594559*10^47) 80 (tree root5) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a5_9 : part (25851967874172695608416851302468835938*10^42) (258519678741726956087599758017725501825*10^41) 80 (tree root5) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a5_16 : part (28975270670388357462817025873519*10^48) (5652835218762771710106712948023512*10^46) 80 (tree root5) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a8_3 : part (936287992059729707831059001*10^53) (10^80) 80 (tree root8) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a12_3 : part (50729510609619176331638805033*10^51) (5512392717422496291513468596041031*10^46) 80 (tree root12) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a12_10 : part (55177315641505368157360176561354*10^48) (55177315646409231181787651175968374*10^45) 80 (tree root12) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a12_17 : part (551773156469431168411673879464284466111000001000000000000000001*10^17) (551773156469431168411673879464284466116000000000001000001*10^23) 80 (tree root12) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a12_24 : part (5517731564694361758881*10^58) (551773156469486136169866437108175*10^47) 80 (tree root12) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a12_31 : part (551778608612837131750447303425449151325*10^41) (5562353040887291216483763165282088971*10^43) 80 (tree root12) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a15_2 : part (63712007945478669488074933741929747984*10^41) (637125761087835221173186310739723751*10^43) 80 (tree root15) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a21_0 : part 0 (10^80) 80 (tree root21) 0 = true := by decide +kernel
end LowFour

namespace LowFive
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_3 : part (11101*10^8) (20001001*10^6) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_10 : part 1000000000002010000 (100100000001*10^7) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_17 : part (20001*10^16) 1000000010100000000100 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_24 : part (1000000000000000011*10^5) (1000000010000000002*10^5) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_31 : part 5000000000001000110000010 5000000000010100000101000 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_38 : part 5000000200000010000010000 (500000100001000101*10^7) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_45 : part 5000110010000000000000010 (50010000000001001*10^8) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_52 : part (50200001*10^17) (51000000000100001001*10^5) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_59 : part 54000010000000100000000010 (540100000000000000101*10^5) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_66 : part (541000000000000001*10^9) 591000000000000000000002001 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_73 : part (5960000010001*10^14) (59600100000101*10^13) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_80 : part (5912000100000011*10^12) 5912100000000000000000000011 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_87 : part (9349000000000000000002*10^6) (541910000000001000000001*10^5) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_94 : part (59174101*10^21) (5917900000000001001001*10^7) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_101 : part 541961000000000100000000001000 (590146*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_108 : part (591791100000001*10^15) (591796000000000001001001*10^6) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_115 : part (4858002*10^24) (54196680000000001*10^14) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_122 : part 5917961000001000000100000000010 5917961001000000010000000000100 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_129 : part (596614600000000100001*10^10) (9349333001000000001*10^12) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_136 : part 59179111001000000000000000010000 59179614000000000000000002010000 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_143 : part (5917961900000200000001*10^10) (591796190011*10^20) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_150 : part (5419668040000001*10^17) (585190574*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_157 : part (5917961940000000000000101001*10^5) (59179619400000001000100001*10^7) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_164 : part (591796199010000010001*10^12) 591796681000000100000000000010000 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_171 : part 5419668099000000000000000000000010 (5912983331*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_178 : part 5917961940000000000000010000001001 (59179619400000000100000010001*10^5) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_185 : part (591796194501000000010000001*10^7) (591796199400000010000000001*10^7) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_192 : part (54141877048*10^24) (5419668045200000001001*10^13) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_199 : part 59179111209000100000000000000010000 (591796144240000000001*10^14) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_206 : part 59179619407000000000010000000010000 (591796194070000001100001*10^11) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_213 : part (59661416198*10^24) 59661416696010000000000000000000001 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_220 : part (590146572258*10^24) (5912988812640000000000001000001*10^5) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_227 : part (59179614473*10^25) (59179619402900000000000001*10^10) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_234 : part (591796194079000000010002*10^12) 591796194079000100000000000000100001 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_241 : part 596614166910000000000000010000000001 596614658617000000000000000000000001 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_248 : part (5468838754229000001*10^18) (5912938096239*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_255 : part (591795539325*10^25) 5917961442449000001000000000000000100 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_262 : part (5917961940742101*10^21) (59179619407470000000000101*10^11) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_269 : part (59179619998120100000001*10^14) (5917966862685*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_276 : part (9349879*10^30) (54146352863813*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_283 : part (59163113886513000000000000001*10^9) (59174636478324000000000000001*10^9) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_290 : part 59179619402490000000000100000000010000 (5917961940731800000000000001*10^10) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_297 : part 59179619407478000000000010010000010000 (59179619407478000001000000000001*10^6) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_304 : part (59179663195851*10^24) (591796686761920000100000000001*10^8) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_311 : part (93498207011428*10^24) (436630095951264*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_318 : part 591298881269706000000000000000000000020 (591631182*10^30) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_325 : part (5917961442444501001*10^20) (591796149161427*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_332 : part (591796194074731001000000000002*10^9) (59179619407473110001*10^19) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_339 : part (5917961940796580000000000100001*10^8) (5917961945664330100000000000000001*10^5) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_346 : part 596614166915488000000000000000000010000 (596619083986388*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_353 : part (5419668045214898000000000000000001*10^6) (54196680457121071*10^23) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_360 : part (5917463647334132*10^24) 5917463647832435000100000000000000010000 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_367 : part (5917961496*10^30) (591796194024906200010000001*10^13) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_374 : part (59179619407473600001000001000001*10^8) 5917961940747360100000000000000000010100 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_381 : part (5917961940796530000000001*10^15) (5917961945614502*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_388 : part (5966141161941521*10^24) (59661416691548340000001*10^17) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_395 : part (436630090486*10^29) (541916083290717671*10^23) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_402 : part (5912988812696*10^28) (59129888126970182000001*10^18) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_409 : part (59179111209580613*10^24) (59179503610093551*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_416 : part (591796194074238291000000000000000001*10^5) (59179619407473156*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_423 : part (5917961940747365900000000000000101*10^7) 59179619407473659000000010000000000010010 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_430 : part (59179619456643373000001000000000001*10^6) (59179619490962956*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_437 : part 59661416691548340000000000000000000001000 (59661416691548837*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_444 : part (43663009546946226*10^25) (5419160832907692390001*10^20) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_451 : part (591298831439969359*10^24) (591298881269758105*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_458 : part (59179111204618*10^28) (59179111204663411910000000000001*10^10) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_465 : part (5917961940249531850000000000000000001*10^5) 591796194073133894000000000000000000010000 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_472 : part (5917961940747834610000001001001*10^11) (591796194074783461000110000001*10^12) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_479 : part 591796194074783958000000000000000100000001 591796194074788388000000000000000000010000 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_486 : part (5917961999817553171*10^23) (591796686263675123*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_493 : part (596663336634938727*10^24) (934933392191968067*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_500 : part (5419618215483788488*10^24) (5419668045714402033*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_507 : part (591298881264540409100000000000000001*10^7) (591298881264540990400000000000000001*10^7) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_514 : part (59179111204142115430000000000001*10^11) (59179111204142607*10^26) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_521 : part (5917961940291428107*10^24) (5917961940296401738000000010000001*10^9) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_528 : part (59179619407947045430000000000000000101*10^5) 5917961940794704543000000001000001000010000 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_535 : part (5917961940794704548002*10^21) (5917961940794704592000000000000001*10^9) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_542 : part 5917961945612775493000001000000000000010000 (59179619456619451181*10^23) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_549 : part (5961168531152453486*10^24) (5966141664129675661*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_556 : part (93493389049949190070000000001*10^14) (934933895312480827*10^25) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_563 : part (54196680400356080565101*10^21) (54196680493740460652*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_570 : part (5912988817337657338*10^25) (591631138349582726*10^26) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_577 : part (591791112510125634201*10^23) (59179111251061733149*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_584 : part (59179619404046856557000000001*10^15) (59179619404096686833000000100000000001*10^6) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_591 : part (59179619454817469035*10^24) 59179619454817469572000000000000000000001000 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_598 : part 59179619454817967383000001010000000000000001 (591796194548179673830010001001*10^14) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_605 : part (5917961945481796787500100000000001*10^10) 59179619454866147008000000000000001000000100 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_612 : part (59179663646425344893*10^24) (59179668624536422959*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_619 : part (59661416698587988197*10^24) (59666333616280202349*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_626 : part (98311351042619967844001*10^21) (535360241533307*10^30) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_633 : part (54688382808358806052501*10^22) (590146570943367118063000001*10^18) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_640 : part (5917413390042467047*10^26) (591746312132864208323*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_647 : part (59179116938942670063100000001*10^16) (5917911693894267597061*10^23) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_654 : part (59179614241800492728300000000001*10^13) (5917961424180098442*10^26) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_661 : part (59179614241805475751400000100001*10^13) (5917961424180547575640000000000000001001*10^5) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_668 : part (591796142418054757569000010000000001*10^9) 591796142418054757569010000000000000000010000 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_675 : part 591796142467224471389000100000000000000000001 (5917961428447847487*10^26) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_682 : part (591796191189465664412*10^24) (59179619168775291*10^28) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_689 : part 596116801032567161432000000000000000000010000 (596614114834532677289*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_696 : part (9349338480002212748*10^26) 934933848000226755651000000010000000000001000 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_703 : part (54191188849344719651*10^26) (5419611275019231521823*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_710 : part (5912433922724099868275*10^24) (59129361572405*10^32) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_717 : part (591741109072162262276100001*10^19) (5917411090771452481902000001*10^18) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_724 : part (5917914216297312324225000001*10^18) (59179142162973615934650000001*10^17) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_731 : part (5917919293240525567767*10^24) (591791929329035040009800000000000002*10^10) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_738 : part (591791929827333134106000000001000000001*10^7) (5917919298273331390727*10^24) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_745 : part (59179192982733363240460000000010000000001*10^5) 5917919298273336324046000010000000000000100001 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_752 : part (5917919298273336373216010000000001*10^12) 5917919298273336816733010000000000000000000100 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_759 : part (5917919298278253397296*10^24) 5917919298760055746617000000000000000000000010 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_766 : part (591796343*10^37) (5917968463431115193579000000000001*10^12) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_773 : part (5966198434393202021532000000001*10^15) (5966198434393202070707001*10^21) 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a0_780 : part (9349385614608945424321*10^24) 9349385614608945424829100000000000000000000100 46 (tree root0) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a1_2 : part (6416999058266705092628*10^24) (64169991605321264*10^29) 46 (tree root1) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a5_1 : part (1345447506*10^36) (134598638442525206*10^28) 46 (tree root5) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a5_8 : part (689661603309563796*10^28) (10^46) 46 (tree root5) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a8_4 : part (254857867167919*10^31) (258512890568924680786*10^25) 46 (tree root8) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a8_11 : part 2585196719603553815290000000000000000000000010 (2585196780636853048976*10^24) 46 (tree root8) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a8_18 : part 2585196787417269560841000000000100100000000100 2585196787417269560841000001010000000000000100 46 (tree root8) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a8_25 : part (2585196787417293975321000001*10^18) (2585196787417574642*10^27) 46 (tree root8) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a8_32 : part (258540964702679814176*10^25) (2585409647701710878351*10^24) 46 (tree root8) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a8_39 : part (2897527067038835746213*10^24) (2897527067069036829371000000000001*10^12) 46 (tree root8) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a9_0 : part 0 (10^46) 46 (tree root9) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a16_0 : part 0 (41916524*10^38) 46 (tree root16) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a16_7 : part (9362879920545213300273*10^24) (93628799205452133051190001000000000000001*10^5) 46 (tree root16) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a16_14 : part (98873652778574175*10^29) (10^46) 46 (tree root16) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a19_0 : part 0 (10^46) 46 (tree root19) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a21_5 : part (178462094653035338061*10^24) (17846759039309763*10^28) 46 (tree root21) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a21_12 : part (5072951060961962255683*10^24) (5072951516096626947901*10^24) 46 (tree root21) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a21_19 : part (5512397224296278118847*10^24) (55172089204909*10^32) 46 (tree root21) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a21_26 : part (5517731020810641210792000001*10^18) (5517731020810641765813*10^24) 46 (tree root21) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a21_33 : part (551773156415053681039700000000000001*10^10) (55177315641505368157360101*10^20) 46 (tree root21) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a21_40 : part 5517731564694311630773000000000000000000000010 5517731564694311684111000000000010000000000100 46 (tree root21) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a21_47 : part (5517731564694311684116000101000000001*10^9) (5517731564694311684116100000000001*10^12) 46 (tree root21) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a21_54 : part (55177315646943617588860000001*10^17) (551773156469436610763900002*10^19) 46 (tree root21) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a21_61 : part (5517731569151125143715*10^24) (5517731569156563980414000000001*10^15) 46 (tree root21) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a21_68 : part (551773602689778*10^31) (5517742805111136867408*10^24) 46 (tree root21) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a21_75 : part (5523633230368969291141*10^24) (55623095578677678*10^29) 46 (tree root21) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a21_82 : part (56202414354866184730890001*10^20) (6696*10^42) 46 (tree root21) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a27_0 : part 0 (117851832*10^36) 46 (tree root27) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a27_7 : part 637120079454786694880000000000100000000000100 (63712007945948349*10^28) 46 (tree root27) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a27_14 : part (58088621431*10^35) (10^46) 46 (tree root27) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a34_0 : part 0 (10^46) 46 (tree root34) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a40_1 : part (43251000111644656494*10^26) (4325464952618647536875*10^24) 46 (tree root40) 0 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem interval_a44_0 : part 0 (10^46) 46 (tree root44) 0 = true := by decide +kernel
end LowFive
