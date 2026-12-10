// SPDX-License-Identifier: MIT
pragma solidity >=0.8.0;
contract T {
    uint256 public total;
    function f(uint256 a, uint256 b) external returns (uint256) {
        uint256 c = (a + b) * 3 - (a ^ b);
        total += c >> 2;
        return c / (b | 1);
    }
}
